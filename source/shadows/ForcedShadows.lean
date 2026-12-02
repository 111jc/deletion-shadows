import Std

/-!
# Forced deletion shadows of insertion coverings
Research manuscript signed by 梁家聪. The only dependency is Lean 4.19.0.
A word is a list in its ordinary left-to-right order. List.Sublist is the
standard (not necessarily contiguous) subsequence relation.
-/

namespace ForcedShadows
open List

abbrev Word := List Bool

/-- Every descendant formed by at most r deletions still contains w. -/
def Robust {α : Type} (r : Nat) (w z : List α) : Prop :=
  ∀ d, d <+ z → z.length ≤ d.length + r → w <+ d

def Protected {α : Type} (r : Nat) (w : List α) : Prop :=
  ∃ z, z.length = w.length + 2*r ∧ Robust r w z

/-- Only the length-(m+r) layer of the predicate C is used. -/
def InsertionCover {α : Type} (m r : Nat) (C : List α → Prop) : Prop :=
  ∀ z : List α, z.length = m + 2*r →
    ∃ c, C c ∧ c.length = m+r ∧ c <+ z

def Forced {α : Type} (r : Nat) (w : List α) : Prop :=
  ∀ C : List α → Prop, InsertionCover w.length r C →
    ∃ c, C c ∧ c.length = w.length+r ∧ w <+ c

theorem forced_iff_protected {α : Type} (r : Nat) (w : List α) :
    Forced r w ↔ Protected r w := by
  classical
  constructor
  · intro hf
    apply Classical.byContradiction
    intro hn
    have hc : InsertionCover w.length r (fun c => ¬ w <+ c) := by
      intro z hz
      have hnr : ¬ Robust r w z := fun h => hn ⟨z, hz, h⟩
      simp only [Robust, Classical.not_forall, Classical.not_imp] at hnr
      obtain ⟨d, hd, hl, ha⟩ := hnr
      have hk : w.length+r ≤ d.length := by omega
      exact ⟨d.take (w.length+r), fun h => ha (h.trans (take_sublist ..)),
        by simp [Nat.min_eq_left hk], (take_sublist ..).trans hd⟩
    obtain ⟨_, no, _, yes⟩ := hf _ hc
    exact no yes
  · rintro ⟨z, hz, hr⟩ C hc
    obtain ⟨c, hm, hl, hs⟩ := hc z hz
    exact ⟨c, hm, hl, hr c hs (by omega)⟩

private theorem interpolate {u v : Word} (h : u <+ v) (k : Nat)
    (lo : u.length ≤ k) (hi : k ≤ v.length) :
    ∃ e, u <+ e ∧ e <+ v ∧ e.length = k := by
  induction h generalizing k with
  | slnil => exact ⟨[], .refl _, .refl _, by simp_all⟩
  | @cons l t a h ih =>
    by_cases hk : k ≤ t.length
    · obtain ⟨e, he, ht, hlen⟩ := ih k lo hk
      exact ⟨e, he, ht.cons _, hlen⟩
    · exact ⟨a::t, h.cons _, .refl _, by simp_all; omega⟩
  | @cons₂ l t a _ ih =>
    cases k with
    | zero => simp at lo
    | succ k =>
      obtain ⟨e, he, ht, hlen⟩ := ih k (by simpa using lo) (by simpa using hi)
      exact ⟨a::e, he.cons₂ _, ht.cons₂ _, by simp [hlen]⟩

/-- Intersect two sets of surviving positions in the same ambient word. -/
private theorem pullback {y z : Word} (hy : y <+ z) {d : Word} (hd : d <+ z) :
    ∃ v, v <+ y ∧ v <+ d ∧ y.length+d.length ≤ z.length+v.length := by
  induction hy generalizing d with
  | slnil =>
    have := List.sublist_nil.mp hd
    subst d
    exact ⟨[], .refl _, .refl _, by decide⟩
  | cons a _ ih =>
    cases hd with
    | cons _ h =>
      obtain ⟨v, hv, hv', hn⟩ := ih h
      exact ⟨v, hv, hv', by simp_all; omega⟩
    | cons₂ _ h =>
      obtain ⟨v, hv, hv', hn⟩ := ih h
      exact ⟨v, hv, hv'.cons _, by simp_all; omega⟩
  | cons₂ a _ ih =>
    cases hd with
    | cons _ h =>
      obtain ⟨v, hv, hv', hn⟩ := ih h
      exact ⟨v, hv.cons _, hv', by simp_all; omega⟩
    | cons₂ _ h =>
      obtain ⟨v, hv, hv', hn⟩ := ih h
      exact ⟨a::v, hv.cons₂ _, hv'.cons₂ _, by simp_all; omega⟩

private theorem robust_mono {r : Nat} {w y z : Word} (h : Robust r w y) (hy : y <+ z) :
    Robust r w z := by
  intro d hd hl
  obtain ⟨v, hv, hv', hn⟩ := pullback hy hd
  exact (h v hv (by omega)).trans hv'

private theorem robust_comp {r s : Nat} {w y z : Word} (small : Robust r w y) (big : Robust s y z) :
    Robust (r+s) w z := by
  intro d hd hl
  obtain ⟨e, he, he', hn⟩ := interpolate hd (min z.length (d.length+r))
    (by have := hd.length_le; omega) (Nat.min_le_left ..)
  have hye := big e he' (by omega)
  exact robust_mono small hye d he (by omega)

private theorem robust_zero (w : Word) : Robust 0 w w := by
  intro d hd h
  rw [hd.eq_of_length_le (by omega)]
  exact .refl _

private theorem protected_tail {α : Type} {r : Nat} {a : α} {w : List α}
    (h : Protected r (a::w)) : Protected r w := by
  obtain ⟨z, hz, hr⟩ := h
  cases z with
  | nil => simp at hz; omega
  | cons b z =>
    refine ⟨z, by simp at hz; omega, ?_⟩
    intro d hd hl
    exact (hr (b::d) (hd.cons₂ b) (by simp_all; omega)).of_cons_cons

private theorem protected_rev {α : Type} {r : Nat} {w : List α}
    (h : Protected r w) : Protected r w.reverse := by
  obtain ⟨z, hz, hr⟩ := h
  refine ⟨z.reverse, by simpa using hz, ?_⟩
  intro d hd hl
  have hrev := hr d.reverse (by simpa using hd.reverse) (by simpa using hl)
  simpa using hrev.reverse

private theorem protected_drop_left {α : Type} {r : Nat} {w : List α} (p : List α)
    (h : Protected r (p++w)) :
    Protected r w := by
  induction p with
  | nil => exact h
  | cons _ _ ih => exact ih (protected_tail h)

theorem protected_factor {α : Type} {r : Nat} {w : List α} (p s : List α)
    (h : Protected r (p++w++s)) :
    Protected r w := by
  have h' : Protected r (w++s) := protected_drop_left p (by simpa [List.append_assoc] using h)
  have h'' : Protected r (s.reverse++w.reverse) := by simpa using protected_rev h'
  simpa using protected_rev (protected_drop_left _ h'')


/-- An alternating prefix of length t followed by a run of length j in
the next symbol. The initial prefix can be empty. -/
def core (a : Bool) : Nat → Nat → Word
  | 0, j => replicate j a
  | t+1, j => a :: core (!a) t j

def Normal (w : Word) : Prop :=
  w = [] ∨ ∃ a p t j, w = replicate p a ++ core a t (j+1)

@[simp] private theorem core_length (a : Bool) (t j : Nat) :
    (core a t j).length = t+j := by
  induction t generalizing a with
  | zero => simp [core]
  | succ t ih => simp [core, ih]; omega

private theorem robust_prepend {a : Bool} {w z : Word} (h : Robust 1 w z) (spare : a::w <+ z) :
    Robust 1 (a::w) (a::z) := by
  intro d hd hl
  cases hd with
  | cons _ hs =>
    have he := hs.eq_of_length_le (by simp at hl; omega)
    simpa [he] using spare
  | cons₂ _ hs =>
    exact (h _ hs (by simpa using hl)).cons₂ _

private theorem core_step (a : Bool) (t j : Nat) :
    Robust 1 (core a t j) (a::(!a)::core a t j) := by
  induction t generalizing a with
  | zero =>
    intro d hd hl
    apply List.le_count_iff_replicate_sublist.mp
    have hb := hd.le_count a
    have he : (a :: (!a) :: core a 0 j).count a = j+1 := by cases a <;> simp [core]
    rw [he] at hb
    omega
  | succ t ih =>
    apply robust_prepend
    · simpa [core] using ih (!a)
    · exact (List.Sublist.refl (a :: core (!a) t j)).cons _

private theorem padded_step (a : Bool) (p t j : Nat) :
    Robust 1 (replicate p a ++ core a t j) (replicate p a ++ core a (t+2) j) := by
  induction p with
  | zero => simpa [core] using core_step a t j
  | succ p ih =>
    apply robust_prepend ih
    have base : a :: core a t j <+ core a (t+2) j := by
      simp [core, List.cons_sublist_cons]
    have hx := base.append_left (replicate p a)
    have shift : a :: (replicate p a ++ core a t j) = replicate p a ++ a :: core a t j := by
      calc
        _ = replicate (p+1) a ++ core a t j := rfl
        _ = _ := by rw [List.replicate_succ', List.append_assoc]; rfl
    rw [shift]
    exact hx

theorem normal_protected {w : Word} (hw : Normal w) (r : Nat) : Protected r w := by
  rcases hw with rfl | ⟨a,p,t,n,rfl⟩
  · exact ⟨replicate (2*r) false, by simp, fun _ _ _ => List.nil_sublist _⟩
  let j := n+1
  change Protected r (replicate p a ++ core a t j)
  refine ⟨replicate p a ++ core a (t+2*r) j, by simp; omega, ?_⟩
  induction r with
  | zero => simpa using robust_zero (replicate p a ++ core a t j)
  | succ r ih =>
    have h := robust_comp ih (padded_step a p (t+2*r) j)
    simpa only [Nat.mul_succ, Nat.add_assoc] using h


/-- A maximal constant prefix stops at the complementary bit. -/
private theorem splitLead (a : Bool) (w : Word) :
    (∃ t, w = replicate t a) ∨ (∃ t v, w = replicate t a ++ (!a)::v) := by
  induction w with
  | nil => exact .inl ⟨0, rfl⟩
  | cons b w ih =>
    by_cases e : b = a
    · subst b
      rcases ih with ⟨t, rfl⟩ | ⟨t,v,rfl⟩
      · exact .inl ⟨t+1, rfl⟩
      · exact .inr ⟨t+1,v,rfl⟩
    · have eb : b = !a := by cases a <;> cases b <;> simp_all
      exact .inr ⟨0,w,by simp [eb]⟩

def block (a : Bool) (k : Nat) : Word := a :: (replicate k (!a) ++ [a])

def Obstructed (w : Word) : Prop :=
  ∃ a k p s, 2 ≤ k ∧ w = p ++ block a k ++ s

private theorem bad_prepend {w} (p : Word) (h : Obstructed w) : Obstructed (p++w) := by
  obtain ⟨a,k,l,s,hk,rfl⟩ := h
  exact ⟨a,k,p++l,s,hk,by simp [List.append_assoc]⟩

private theorem parseTail (a : Bool) (w : Word) :
    (∃ t j, a::w = core a t (j+1)) ∨ Obstructed ((!a)::a::w) := by
  induction w generalizing a with
  | nil => exact .inl ⟨0,0,rfl⟩
  | cons b w ih =>
    by_cases e : b = a
    · subst b
      rcases splitLead a w with ⟨t,rfl⟩ | ⟨t,v,rfl⟩
      · exact .inl ⟨0,t+1,rfl⟩
      · exact .inr ⟨!a,t+2,[],v,by omega,by simp [block, List.replicate_succ]⟩
    · have eb : b = !a := by cases a <;> cases b <;> simp_all
      rcases ih b with ⟨t,j,ht⟩ | h
      · exact .inl ⟨t+1,j,by simp only [core, ← eb, ← ht]⟩
      · exact .inr (by simpa [eb] using bad_prepend [!a] h)

theorem parse (w : Word) : Normal w ∨ Obstructed w := by
  cases w with
  | nil => exact .inl (.inl rfl)
  | cons a w =>
    rcases splitLead a w with ⟨t,rfl⟩ | ⟨t,v,rfl⟩
    · exact .inl (.inr ⟨a,0,0,t,rfl⟩)
    · rcases parseTail (!a) v with ⟨k,j,he⟩ | h
      · refine .inl (.inr ⟨a,t,k+1,j,?_⟩)
        rw [core, ← he]
        change replicate (t+1) a ++ _ = _
        rw [List.replicate_succ', List.append_assoc]
        rfl
      · apply Or.inr
        have hh := bad_prepend (replicate t a) h
        change Obstructed (replicate (t+1) a ++ _)
        simpa only [List.replicate_succ', List.append_assoc, List.singleton_append,
          Bool.not_not] using hh

/-- Deleting up to r copies of a chosen letter yields the frequency margin. -/
private theorem erase_budget {α : Type} [DecidableEq α] (a : α) (r : Nat) (z : List α) :
    ∃ d, d <+ z ∧ z.length ≤ d.length+r ∧ d.count a = z.count a-r := by
  induction r generalizing z with
  | zero => exact ⟨z,.refl _,by omega,by omega⟩
  | succ r ih =>
    obtain ⟨d,hd,hl,hc⟩ := ih (z.erase a)
    have he := List.le_length_erase (a := a) (l := z)
    exact ⟨d, hd.trans List.erase_sublist, by omega, by simp at hc; omega⟩

private theorem margin {α : Type} [DecidableEq α] {r : Nat} {w z : List α}
    (hr : Robust r w z) (a : α) (ha : 0 < w.count a) :
    w.count a+r ≤ z.count a := by
  obtain ⟨d,hd,hl,hc⟩ := erase_budget a r z
  have hle := (hr d hd hl).count_le a
  omega

private theorem binary_counts (z : Word) (a : Bool) :
    z.count a + z.count (!a) = z.length := by
  induction z with
  | nil => rfl
  | cons b z ih => cases a <;> cases b <;> simp_all [List.count_cons] <;> omega

/-- A gap is measured between consecutive occurrences of a. -/
private def Spaced (a : Bool) (k : Nat) (z : Word) : Prop :=
  ∀ p s t, z = p ++ block a t ++ s → k ≤ t

private theorem spaced_suffix {a k z} (p : Word) (h : Spaced a k (p++z)) : Spaced a k z := by
  intro l s t e
  exact h (p++l) s t (by simp [e, List.append_assoc])

private theorem spaced_count (a : Bool) (k : Nat) (z : Word) (h : Spaced a k z) :
    z.count a * k ≤ z.count (!a) + k := by
  cases z with
  | nil => simp
  | cons b z =>
    by_cases hb : b = a
    · subst b
      rcases splitLead (!a) z with ⟨t,rfl⟩ | ⟨t,s,e⟩
      · cases a <;> simp [List.count_replicate]
      · simp only [Bool.not_not] at e
        subst z
        have form : a :: (replicate t (!a) ++ a :: s) = block a t ++ s := by simp [block]
        have ht : k ≤ t := h [] s t (by simpa using form)
        have hs : Spaced a k (a::s) := spaced_suffix (a::replicate t (!a)) h
        have ih := spaced_count a k (a::s) hs
        have cn : (replicate t (!a)).count a = 0 := by cases a <;> simp [List.count_replicate]
        have ne : a ≠ !a := by cases a <;> decide
        simp only [List.count_cons_self, List.count_cons_of_ne ne, List.count_append,
          cn, List.count_replicate_self, Nat.zero_add, Nat.add_mul, Nat.one_mul] at ih ⊢
        omega
    · have eb : b = !a := by cases a <;> cases b <;> simp_all
      have ih := spaced_count a k z (spaced_suffix [b] h)
      rw [List.count_cons_of_ne hb, eb, List.count_cons_self]
      omega
termination_by z.length
decreasing_by
  all_goals simp_wf <;> subst_vars <;> simp only [block, List.length_cons, List.length_append,
    List.length_replicate, List.length_nil] at * <;> omega

private theorem strip_foreign {a : Bool} {w v : Word} (p : Nat)
    (h : a::w <+ replicate p (!a) ++ v) : a::w <+ v := by
  induction p with
  | zero => exact h
  | succ p ih =>
    apply ih
    rcases List.sublist_cons_iff.mp h with h' | ⟨u, hu, _⟩
    · exact h'
    · have he : a = !a := (List.cons.inj hu).1
      cases a <;> contradiction

private theorem block_reverse (a : Bool) (t : Nat) : (block a t).reverse = block a t := by
  simp [block, List.append_assoc]

private theorem extract_gap (a : Bool) (k t p s : Nat)
    (h : block a k <+ replicate p (!a) ++ block a t ++ replicate s (!a)) : k ≤ t := by
  rw [List.append_assoc] at h
  have h1 : block a k <+ block a t ++ replicate s (!a) := strip_foreign p h
  have h2 : block a k <+ replicate s (!a) ++ block a t := by
    simpa [block_reverse] using h1.reverse
  have h3 : block a k <+ block a t := strip_foreign s h2
  have := h3.length_le
  simp [block] at this
  omega

private theorem block_impossible (r k : Nat) (a : Bool) (hr : 0 < r) (hk : 2 ≤ k) :
    ¬ Protected r (block a k) := by
  rintro ⟨z,hz,rob⟩
  have ca : (block a k).count a = 2 := by cases a <;> simp [block,List.count_replicate]
  have cb : (block a k).count (!a) = k := by cases a <;> simp [block]
  have la : (block a k).length = k+2 := by simp [block]
  have ha := margin rob a (by omega)
  have hb := margin rob (!a) (by omega)
  have total := binary_counts z a
  have az : z.count a = r+2 := by omega
  have bz : z.count (!a) = r+k := by omega
  have hs : Spaced a k z := by
    intro p s t he
    let b := !a
    let d := replicate (p.count b) b ++ block a t ++ replicate (s.count b) b
    have hp : replicate (p.count b) b <+ p := List.le_count_iff_replicate_sublist.mp (Nat.le_refl _)
    have hq : replicate (s.count b) b <+ s := List.le_count_iff_replicate_sublist.mp (Nat.le_refl _)
    have hd : d <+ z := he ▸ (hp.append (.refl _)).append hq
    have cp := binary_counts p a
    have cs := binary_counts s a
    have ct : (block a t).count a = 2 := by cases a <;> simp [block,List.count_replicate]
    have howmany := az
    rw [he] at howmany
    simp only [List.count_append, ct] at howmany
    have dl : z.length ≤ d.length+r := by
      rw [he]
      simp only [d,b,List.length_append,List.length_replicate]
      omega
    exact extract_gap a k t _ _ (rob d hd dl)
  have allgaps := spaced_count a k z hs
  rw [az,bz,Nat.add_mul,Nat.two_mul] at allgaps
  have double := Nat.mul_le_mul_left r hk
  omega

theorem obstruction_excludes {r w} (hr : 0 < r) (h : Obstructed w) : ¬ Protected r w := by
  obtain ⟨a,k,p,s,hk,rfl⟩ := h
  exact fun good => block_impossible r k a hr hk (protected_factor p s good)

/-- The two equivalent forms of the classification. -/
theorem forced_iff_normal {r : Nat} (hr : 0 < r) (w : Word) :
    Forced r w ↔ Normal w := by
  rw [forced_iff_protected]
  constructor
  · intro h
    rcases parse w with n | o
    · exact n
    · exact False.elim (obstruction_excludes hr o h)
  · exact fun h => normal_protected h r

theorem forced_iff_no_obstruction {r : Nat} (hr : 0 < r) (w : Word) :
    Forced r w ↔ ¬ Obstructed w := by
  constructor
  · intro h o
    exact obstruction_excludes hr o ((forced_iff_protected r w).mp h)
  · intro h
    exact (forced_iff_normal hr w).mpr ((parse w).resolve_right h)


/-- Decode the initial bit and the successive change indicators. -/
def decode (a : Bool) : Word → Word
  | [] => [a]
  | b::s => a :: decode (if b then !a else a) s

private def differences {α : Type} [DecidableEq α] (a : α) : List α → Word
  | [] => []
  | b::s => (b != a) :: differences b s

private theorem decode_head (a : Bool) (v : Word) : (decode a v).head? = some a := by
  cases v <;> rfl

private theorem differences_decode (a : Bool) (v : Word) :
    differences a (decode a v).tail = v := by
  induction v generalizing a with
  | nil => rfl
  | cons b v ih =>
    cases v with
    | nil => cases a <;> cases b <;> rfl
    | cons c v =>
      cases a <;> cases b <;> simp_all [decode, differences]

private theorem decode_injective (a : Bool) {u v : Word} (h : decode a u = decode a v) :
    u = v := by
  simpa only [differences_decode] using congrArg (fun w : Word => differences a w.tail) h

@[simp] private theorem decode_length (a : Bool) (v : Word) :
    (decode a v).length = v.length+1 := by
  induction v generalizing a with
  | nil => rfl
  | cons b v ih => simp [decode,ih]

private theorem decode_false (a : Bool) (p : Nat) (v : Word) :
    decode a (replicate p false ++ v) = replicate p a ++ decode a v := by
  induction p with
  | zero => rfl
  | succ _ ih => simp [List.replicate_succ,decode,ih]

private theorem decode_core (a : Bool) (t j : Nat) :
    decode a (replicate t true ++ replicate j false) = core a t (j+1) := by
  induction t generalizing a with
  | zero =>
    have h := decode_false a j []
    simpa [decode,core,List.replicate_succ'] using h
  | succ _ ih => simp [List.replicate_succ,decode,core,ih]

private theorem decode_runs (a : Bool) (p t j : Nat) :
    decode a (replicate p false ++ replicate t true ++ replicate j false) =
      replicate p a ++ core a t (j+1) := by
  rw [List.append_assoc,decode_false,decode_core]

/-- All masks of the form 1^t 0^j with the given length. -/
private def tails : Nat → List Word
  | 0 => [[]]
  | n+1 => replicate (n+1) false :: (tails n).map (true :: ·)

/-- All masks having one interval of changes, including the empty interval. -/
def masks : Nat → List Word
  | 0 => [[]]
  | n+1 => ((masks n).map (false :: ·)) ++ ((tails n).map (true :: ·))

private theorem tails_spec (n : Nat) (v : Word) :
    v ∈ tails n ↔ v.length = n ∧ ∃ t j, v = replicate t true ++ replicate j false := by
  induction n generalizing v with
  | zero =>
    constructor
    · intro h
      have e : v = [] := by simpa [tails] using h
      exact ⟨by simp [e],0,0,e⟩
    · rintro ⟨h,_⟩
      simp_all [tails]
  | succ n ih =>
    constructor
    · intro h
      rcases List.mem_cons.mp h with e | hm
      · exact ⟨by simp [e],0,n+1,e⟩
      · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hm
        obtain ⟨hl,t,j,rfl⟩ := (ih u).mp hu
        exact ⟨by simp_all,t+1,j,rfl⟩
    · rintro ⟨hl,t,j,rfl⟩
      cases t with
      | zero =>
        have hj : j = n+1 := by simpa using hl
        simp [hj,tails]
      | succ t =>
        apply List.mem_cons.mpr ∘ Or.inr
        apply List.mem_map.mpr
        exact ⟨_,(ih _).mpr ⟨by simp at hl ⊢; omega,t,j,rfl⟩,rfl⟩

private theorem zeros_mem (n : Nat) : replicate n false ∈ masks n := by
  induction n with
  | zero => simp [masks]
  | succ n ih =>
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨_,ih,rfl⟩

private theorem masks_spec (n : Nat) (v : Word) :
    v ∈ masks n ↔ v.length = n ∧
      ∃ p t j, v = replicate p false ++ replicate t true ++ replicate j false := by
  induction n generalizing v with
  | zero =>
    constructor
    · intro h
      have e : v = [] := by simpa [masks] using h
      exact ⟨by simp [e],0,0,0,e⟩
    · rintro ⟨h,_⟩
      simp_all [masks]
  | succ n ih =>
    constructor
    · intro h
      rcases List.mem_append.mp h with hv | hv
      · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
        obtain ⟨hl,p,t,j,rfl⟩ := (ih _).mp hu
        exact ⟨by simp_all,p+1,t,j,rfl⟩
      · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
        obtain ⟨hl,t,j,rfl⟩ := (tails_spec _ _).mp hu
        exact ⟨by simp_all,0,t+1,j,rfl⟩
    · rintro ⟨hl,p,t,j,rfl⟩
      cases p with
      | succ p =>
        apply List.mem_append_left
        apply List.mem_map.mpr
        exact ⟨_,(ih _).mpr ⟨by simp at hl ⊢; omega,p,t,j,rfl⟩,rfl⟩
      | zero =>
        cases t with
        | zero =>
          have hj : j = n+1 := by simpa using hl
          simpa [hj] using zeros_mem (n+1)
        | succ t =>
          apply List.mem_append_right
          apply List.mem_map.mpr
          exact ⟨_,(tails_spec _ _).mpr ⟨by simp at hl ⊢; omega,t,j,rfl⟩,rfl⟩

private theorem map_unique {α β} {l : List α} {f : α → β}
    (hf : ∀ x y, f x = f y → x = y) (hl : l.Nodup) : (l.map f).Nodup :=
  List.pairwise_map.mpr (hl.imp (fun h eq => h (hf _ _ eq)))

private theorem cons_unique (a : Bool) {l : List Word} (h : l.Nodup) :
    (l.map (a :: ·)).Nodup := map_unique (fun _ _ e => (List.cons.inj e).2) h

private theorem tails_unique (n : Nat) : (tails n).Nodup := by
  induction n with
  | zero => simp [tails,List.nodup_cons]
  | succ n ih =>
    apply List.nodup_cons.mpr
    exact ⟨by simp [List.replicate_succ],cons_unique true ih⟩

private theorem masks_unique (n : Nat) : (masks n).Nodup := by
  induction n with
  | zero => simp [masks,List.nodup_cons]
  | succ n ih =>
    apply List.pairwise_append.mpr
    refine ⟨cons_unique false ih,cons_unique true (tails_unique n),?_⟩
    intro x hx y hy
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    simp

/-- Duplicate-free enumeration of exactly the forced words of length n+1. -/
def catalog (n : Nat) : List Word := (masks n).map (decode false) ++ (masks n).map (decode true)

theorem catalog_unique (n : Nat) : (catalog n).Nodup := by
  apply List.pairwise_append.mpr
  refine ⟨map_unique (fun _ _ => decode_injective false) (masks_unique n),
    map_unique (fun _ _ => decode_injective true) (masks_unique n),?_⟩
  intro x hx y hy he
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
  have e := congrArg List.head? he
  simp [decode_head] at e

theorem catalog_spec (n : Nat) {r : Nat} (hr : 0 < r) (w : Word) :
    w ∈ catalog n ↔ w.length = n+1 ∧ Forced r w := by
  rw [forced_iff_normal hr]
  have one (a : Bool) (h : w ∈ (masks n).map (decode a)) : w.length = n+1 ∧ Normal w := by
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
    obtain ⟨hl,p,t,j,hu'⟩ := (masks_spec n u).mp hu
    exact ⟨by simp [hl],.inr ⟨a,p,t,j,by rw [hu',decode_runs]⟩⟩
  constructor
  · intro h
    exact (List.mem_append.mp h).elim (one false) (one true)
  · rintro ⟨hl, hn⟩
    rcases hn with rfl | ⟨a,p,t,j,rfl⟩
    · simp at hl
    · let u := replicate p false ++ replicate t true ++ replicate j false
      have e : decode a u = _ := decode_runs a p t j
      have hlen := decode_length a u
      rw [e] at hlen
      have hu := (masks_spec n u).mpr ⟨by omega,p,t,j,rfl⟩
      have hm := List.mem_map.mpr ⟨u,hu,e⟩
      cases a with
      | false => exact List.mem_append_left _ hm
      | true => exact List.mem_append_right _ hm

private theorem tails_length (n : Nat) : (tails n).length = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tails,ih]

private theorem masks_length (n : Nat) : 2*(masks n).length = n*(n+1)+2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [masks,List.length_append,List.length_map,tails_length]
    have eqn : (n+1)*(n+1+1) = n*(n+1)+(n+1)+(n+1) := by
      rw [Nat.mul_add, Nat.add_mul]
      omega
    omega

theorem catalog_length (n : Nat) : (catalog n).length = (n+1)*n+2 := by
  have h := masks_length n
  rw [Nat.mul_comm (n+1) n]
  simp only [catalog,List.length_append,List.length_map]
  omega


/-- A recoding of the alphabet sends a protected word to a protected word. -/
theorem protected_map {α β : Type} (f : α → β) {w : List α} {r : Nat}
    (h : Protected r w) : Protected r (w.map f) := by
  obtain ⟨z,hz,rob⟩ := h
  refine ⟨z.map f,by simpa using hz,?_⟩
  intro d hd hl
  obtain ⟨c,hc,e⟩ := List.sublist_map_iff.mp hd
  subst d
  exact (rob c hc (by simpa using hl)).map f

private theorem split_counts {α : Type} [DecidableEq α] (a b c : α)
    (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c) (w : List α) :
    (w.filter (fun x => x != a && x != b && x != c)).length +
      w.count a + w.count b + w.count c = w.length := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    by_cases xa : x = a <;> by_cases xb : x = b <;> by_cases xc : x = c <;>
      simp_all [List.filter_cons,List.count_cons] <;> omega

theorem no_three {α : Type} [DecidableEq α] {r : Nat} (hr : 0 < r) {w : List α}
    (h : Protected r w) (a b c : α) (ha : a ∈ w) (hb : b ∈ w) (hc : c ∈ w)
    (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c) : False := by
  obtain ⟨z,hz,rob⟩ := h
  have ha' := margin rob a (List.count_pos_iff.mpr ha)
  have hb' := margin rob b (List.count_pos_iff.mpr hb)
  have hc' := margin rob c (List.count_pos_iff.mpr hc)
  have sy := (rob z (.refl _) (by omega)).filter (fun x => x != a && x != b && x != c)
  have hs := sy.length_le
  have hz' := split_counts a b c ab bc ac z
  have hw' := split_counts a b c ab bc ac w
  omega

/-- Nonbinary classification. The map may identify the two bits, so this
statement includes constant words and singleton alphabets. -/
theorem forced_general {α : Type} [Nonempty α] {r : Nat} (hr : 0 < r) (w : List α) :
    Forced r w ↔ ∃ (f : Bool → α) (v : Word), Normal v ∧ v.map f = w := by
  classical
  rw [forced_iff_protected]
  constructor
  · intro hw
    obtain ⟨base⟩ := ‹Nonempty α›
    have from_pair (a b : α) (hpair : ∀ x ∈ w, x = a ∨ x = b) :
        ∃ (f : Bool → α) (v : Word), Normal v ∧ v.map f = w := by
      let enc := fun x => decide (x ≠ a)
      let dec : Bool → α := fun x => if x then b else a
      have v := protected_map enc hw
      refine ⟨dec,w.map enc,(forced_iff_normal hr _).mp ((forced_iff_protected r _).mpr v),?_⟩
      rw [List.map_map]
      apply Eq.trans _ (List.map_id w)
      apply List.map_congr_left
      intro x hx
      rcases hpair x hx with e | e
      · simp [Function.comp_def,enc,dec,e]
      · by_cases ex : x = a <;> simp [Function.comp_def,enc,dec,ex] <;> simp_all [dec]
    cases w with
    | nil => exact from_pair base base (by simp)
    | cons a w =>
      by_cases other : ∃ b ∈ a::w, b ≠ a
      · obtain ⟨b,hb,ba⟩ := other
        apply from_pair a b
        intro x hx
        by_cases xa : x = a
        · exact .inl xa
        · by_cases xb : x = b
          · exact .inr xb
          · exact False.elim (no_three hr hw a b x (by simp) hb hx (Ne.symm ba) (Ne.symm xb) (Ne.symm xa))
      · exact from_pair a a (fun x hx => .inl (Classical.byContradiction (fun e => other ⟨x,hx,e⟩)))
  · rintro ⟨f,v,hv,rfl⟩
    exact protected_map f (normal_protected hv r)

/-- Binary block lengths at which insertion coverage forces full deletion coverage. -/
def DeletionCover {α : Type} (m r : Nat) (C : List α → Prop) : Prop :=
  ∀ w : List α, w.length = m → ∃ c, C c ∧ c.length = m+r ∧ w <+ c

theorem binary_threshold (r m : Nat) (hr : 0 < r) :
    (∀ C : Word → Prop, InsertionCover m r C → DeletionCover m r C) ↔ m ≤ 3 := by
  constructor
  · intro hall
    apply Classical.byContradiction
    intro hn
    let w := block false (m-2)
    have hl : w.length = m := by simp [w,block]; omega
    have hf : Forced r w := by
      intro C hC
      simpa only [hl] using hall C (by simpa only [hl] using hC) w hl
    have ho : Obstructed w := ⟨false,m-2,[],[],by omega,by simp [w]⟩
    exact (forced_iff_no_obstruction hr w).mp hf ho
  · intro hm C hC w hl
    have hf : Forced r w := (forced_iff_no_obstruction hr w).mpr (by
      rintro ⟨a,k,p,s,hk,e⟩
      rw [e] at hl
      simp [block] at hl
      omega)
    simpa only [hl] using hf C (by simpa only [hl] using hC)


private theorem short_forced {α : Type} [Nonempty α] {r : Nat} (hr : 0 < r)
    (w : List α) (hw : w.length ≤ 2) : Forced r w := by
  apply (forced_general hr w).mpr
  cases w with
  | nil => exact ⟨fun _ => Classical.choice ‹Nonempty α›,[],.inl rfl,rfl⟩
  | cons a w =>
    cases w with
    | nil => exact ⟨fun _ => a,[false],.inr ⟨false,0,0,0,rfl⟩,rfl⟩
    | cons b w =>
      have e : w = [] := by
        apply List.length_eq_zero_iff.mp
        simp only [List.length_cons] at hw
        omega
      subst w
      exact ⟨fun x => if x then b else a,[false,true],.inr ⟨false,0,1,0,rfl⟩,rfl⟩

theorem larger_alphabet_threshold {α : Type} (a b c : α)
    (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c) (r m : Nat) (hr : 0 < r) :
    (∀ C : List α → Prop, InsertionCover m r C → DeletionCover m r C) ↔ m ≤ 2 := by
  classical
  letI : Nonempty α := ⟨a⟩
  constructor
  · intro hall
    apply Classical.byContradiction
    intro hn
    let w := a::b::c::replicate (m-3) a
    have hl : w.length = m := by simp [w]; omega
    have hf : Forced r w := by
      intro C hC
      simpa only [hl] using hall C (by simpa only [hl] using hC) w hl
    exact no_three hr ((forced_iff_protected r w).mp hf) a b c
      (by simp [w]) (by simp [w]) (by simp [w]) ab bc ac
  · intro hm C hC w hl
    simpa only [hl] using short_forced hr w (by omega) C (by simpa only [hl] using hC)

/-- The complement of the upper shadow is the largest codebook that omits w.
It gives an explicit witness for every word excluded by the classification. -/
theorem avoidance_code {α : Type} (r : Nat) (w : List α) :
    InsertionCover w.length r (fun c => ¬ w <+ c) ↔ ¬ Forced r w := by
  classical
  constructor
  · intro cov hf
    obtain ⟨c,no,_,yes⟩ := hf _ cov
    exact no yes
  · intro hn
    apply Classical.byContradiction
    intro hbad
    apply hn
    intro C hc
    apply Classical.byContradiction
    intro hmiss
    apply hbad
    intro z hz
    obtain ⟨c,hm,hl,hs⟩ := hc z hz
    exact ⟨c,fun h => hmiss ⟨c,hm,hl,h⟩,hl,hs⟩


/-- Nonempty intervals of switches on n boundaries. -/
private def live (n : Nat) : List Word := (masks n).erase (replicate n false)

private theorem live_spec {n : Nat} {u : Word} :
    u ∈ live n ↔ u ≠ replicate n false ∧ u ∈ masks n :=
  (masks_unique n).mem_erase_iff

private theorem live_count (n : Nat) : 2*(live n).length = n*(n+1) := by
  have h := masks_length n
  have e : (live n).length = (masks n).length-1 := List.length_erase_of_mem (zeros_mem n)
  omega

private theorem only_false (w : Word) (h : true ∉ w) : w = replicate w.length false := by
  induction w with
  | nil => rfl
  | cons b s ih =>
    cases b with
    | false => exact congrArg (false :: ·) (ih (fun e => h (.tail _ e)))
    | true => exact False.elim (h (by simp))

private theorem decode_zero (n : Nat) : decode false (replicate n false) = replicate (n+1) false := by
  simpa [decode,List.replicate_succ'] using decode_false false n []

private theorem live_has_true {u n} (h : u ∈ live n) : true ∈ decode false u := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨hne,hm⟩ := live_spec.mp h
  have hl := ((masks_spec n u).mp hm).1
  have e := only_false _ hn
  rw [decode_length,hl,← decode_zero] at e
  exact hne (decode_injective false e)

private def palette {α : Type} (a b : α) (bit : Bool) : α := if bit then b else a
private def paint {α : Type} (a b : α) (u : Word) : List α := (decode false u).map (palette a b)

private theorem paint_head {α} (a b : α) (u : Word) : (paint a b u).head? = some a := by
  cases u <;> rfl

private theorem paint_mem {α} (a b : α) {u : Word} {x} (h : x ∈ paint a b u) :
    x = a ∨ x = b := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  cases i <;> simp [palette]

private theorem other_mem {α} (a b : α) {n u} (h : u ∈ live n) : b ∈ paint a b u :=
  List.mem_map.mpr ⟨true,live_has_true h,rfl⟩

private theorem paint_inj {α} {a b : α} (hab : a ≠ b) {u v} (h : paint a b u = paint a b v) :
    u = v := by
  apply decode_injective false
  apply (List.map_inj_right (f := palette a b) _).mp h
  intro x y e
  cases x <;> cases y <;> simp_all [palette]

private theorem decode_flip (a : Bool) (u : Word) : (decode a u).map Bool.not = decode (!a) u := by
  induction u generalizing a with
  | nil => rfl
  | cons b u ih => cases b <;> simp [decode,ih]

private theorem recode {α} (f : Bool → α) (b : Bool) (u : Word) :
    (decode b u).map f = paint (f b) (f (!b)) u := by
  cases b with
  | false =>
    apply List.map_congr_left
    intro x _
    cases x <;> rfl
  | true =>
    rw [← (show !false = true from rfl),← decode_flip, List.map_map]
    apply List.map_congr_left
    intro x _
    cases x <;> rfl

private theorem flat_length {α β} (s : List α) (f : α → List β) (k : Nat)
    (h : ∀ x ∈ s, (f x).length = k) : (s.flatMap f).length = s.length*k := by
  induction s with
  | nil => simp
  | cons a s ih =>
    have ha := h a (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    simp [ha,ht,Nat.add_mul,Nat.add_comm]

private theorem flat_unique {α β} (s : List α) (f : α → List β) (hl : s.Nodup)
    (localUnique : ∀ x ∈ s, (f x).Nodup)
    (sep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ∀ z ∈ f x, z ∉ f y) :
    (s.flatMap f).Nodup := by
  induction s with
  | nil => simp
  | cons x s ih =>
    obtain ⟨hx,hs⟩ := List.nodup_cons.mp hl
    apply List.pairwise_append.mpr
    refine ⟨localUnique x (by simp), ih hs (fun y hy => localUnique y (by simp [hy]))
      (fun u hu v hv => sep u (by simp [hu]) v (by simp [hv])), ?_⟩
    intro z hz z' hz' e
    obtain ⟨y,hy,hy'⟩ := List.mem_flatMap.mp hz'
    exact sep x (by simp) y (by simp [hy]) (fun ex => hx (ex ▸ hy)) z hz (e ▸ hy')

private def paletteRow {α : Type} [DecidableEq α] (alphabet : List α) (n : Nat) (a : α) :
    List (List α) :=
  replicate (n+1) a :: (alphabet.erase a).flatMap (fun b => (live n).map (paint a b))

/-- A finite alphabet is supplied as an ordinary list without duplicates. -/
def paletteCatalog {α : Type} [DecidableEq α] (alphabet : List α) (n : Nat) : List (List α) :=
  alphabet.flatMap (paletteRow alphabet n)

private theorem row_head {α} [DecidableEq α] {s : List α} {n a w}
    (h : w ∈ paletteRow s n a) : w.head? = some a := by
  rcases List.mem_cons.mp h with rfl | hm
  · rfl
  · obtain ⟨b,_,hu⟩ := List.mem_flatMap.mp hm
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hu
    exact paint_head a b u

private theorem row_unique {α} [DecidableEq α] {s : List α} (hs : s.Nodup) (n a) :
    (paletteRow s n a).Nodup := by
  apply List.nodup_cons.mpr
  constructor
  · intro h
    obtain ⟨b,hb,hm⟩ := List.mem_flatMap.mp h
    obtain ⟨u,hu,e⟩ := List.mem_map.mp hm
    have hmem := other_mem a b hu
    rw [e] at hmem
    exact (hs.mem_erase_iff.mp hb).1 (List.eq_of_mem_replicate hmem)
  · apply flat_unique _ _ (hs.erase a)
    · intro b hb
      exact map_unique (fun _ _ => paint_inj (Ne.symm (hs.mem_erase_iff.mp hb).1))
        ((masks_unique n).erase _)
    · intro b hb c _ hbc z hm hn
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hm
      obtain ⟨v,_,e⟩ := List.mem_map.mp hn
      have mem := other_mem a b hu
      rw [←e] at mem
      exact (paint_mem a c mem).elim (hs.mem_erase_iff.mp hb).1 hbc

theorem palette_unique {α} [DecidableEq α] {s : List α} (hs : s.Nodup) (n) :
    (paletteCatalog s n).Nodup := by
  apply flat_unique _ _ hs (fun a _ => row_unique hs n a)
  intro a _ b _ ne w h1 h2
  exact ne (Option.some.inj ((row_head h1).symm.trans (row_head h2)))

private theorem paint_constant {α} (a : α) (u : Word) :
    paint a a u = replicate (u.length+1) a := by
  apply List.eq_replicate_iff.mpr
  refine ⟨by simp [paint],?_⟩
  intro x hx
  exact (paint_mem a a hx).elim id id

theorem palette_spec {α : Type} [DecidableEq α] [Nonempty α] (s : List α)
    (hs : s.Nodup) (full : ∀ x, x ∈ s) (n : Nat) {r : Nat} (hr : 0 < r) (w : List α) :
    w ∈ paletteCatalog s n ↔ w.length = n+1 ∧ Forced r w := by
  constructor
  · intro h
    obtain ⟨a,_,hw⟩ := List.mem_flatMap.mp h
    rcases List.mem_cons.mp hw with rfl | hb
    · refine ⟨by simp,(forced_general hr _).mpr ⟨palette a a,decode false (replicate n false),?_,?_⟩⟩
      · rw [decode_zero]
        exact .inr ⟨false,0,0,n,rfl⟩
      · simpa using paint_constant a (replicate n false)
    · obtain ⟨b,_,hm⟩ := List.mem_flatMap.mp hb
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hm
      obtain ⟨hl,p,t,j,e⟩ := (masks_spec n u).mp (live_spec.mp hu).2
      exact ⟨by simp [paint,hl],(forced_general hr _).mpr
        ⟨palette a b,decode false u,.inr ⟨false,p,t,j,by rw [e,decode_runs]⟩,rfl⟩⟩
  · rintro ⟨hl,hf⟩
    obtain ⟨f,v,hn,rfl⟩ := (forced_general hr _).mp hf
    rcases hn with rfl | ⟨bit,p,t,j,rfl⟩
    · simp at hl
    · let u := replicate p false ++ replicate t true ++ replicate j false
      have hu : decode bit u = _ := decode_runs bit p t j
      rw [← hu,recode] at hl ⊢
      have len : u.length = n := by simpa [paint] using hl
      have hm := (masks_spec n u).mpr ⟨len,p,t,j,rfl⟩
      apply List.mem_flatMap.mpr
      refine ⟨f bit,full _,List.mem_cons.mpr ?_⟩
      by_cases eq : f (!bit) = f bit
      · exact .inl (by simp [eq,paint_constant,len])
      · by_cases zero : u = replicate n false
        · apply Or.inl
          simp [paint,zero,decode_zero,palette]
        · exact .inr (List.mem_flatMap.mpr ⟨f (!bit),hs.mem_erase_iff.mpr ⟨eq,full _⟩,
            List.mem_map.mpr ⟨u,live_spec.mpr ⟨zero,hm⟩,rfl⟩⟩)

theorem palette_length {α : Type} [DecidableEq α] (s : List α) (n : Nat) :
    (paletteCatalog s n).length = s.length + s.length*(s.length-1)*((n+1)*n/2) := by
  have e : (live n).length = (n+1)*n/2 := by
    have := live_count n
    rw [Nat.mul_comm (n+1) n]
    omega
  have row (a : α) (ha : a ∈ s) :
      (paletteRow s n a).length = (s.length-1)*(live n).length+1 := by
    simp only [paletteRow,List.length_cons]
    rw [flat_length (s.erase a) _ (live n).length (by simp), List.length_erase_of_mem ha]
  rw [paletteCatalog,flat_length s _ _ row,e,Nat.mul_add,Nat.mul_one,Nat.mul_assoc]
  omega


/-- The actual adjacent-change mask of an input word, in reading order. -/
def changeMask {α : Type} [DecidableEq α] : List α → Word
  | [] => []
  | a::v => differences a v

def IntervalMask (u : Word) : Prop :=
  ∃ p t j, u = replicate p false ++ replicate t true ++ replicate j false

def AtMostTwo {α : Type} (w : List α) : Prop :=
  ∃ a b : α, ∀ x ∈ w, x = a ∨ x = b

private theorem mask_decode (a : Bool) (u : Word) : changeMask (decode a u) = u := by
  have h := differences_decode a u
  cases u <;> exact h

private theorem decode_differences (a : Bool) (w : Word) : decode a (differences a w) = a::w := by
  induction w generalizing a with
  | nil => rfl
  | cons b w ih => cases a <;> cases b <;> simp [differences,decode,ih]

private theorem normal_iff_mask (w : Word) : Normal w ↔ IntervalMask (changeMask w) := by
  constructor
  · rintro (rfl | ⟨a,p,t,j,rfl⟩)
    · exact ⟨0,0,0,rfl⟩
    · rw [← decode_runs,mask_decode]
      exact ⟨p,t,j,rfl⟩
  · intro hs
    cases w with
    | nil => exact .inl rfl
    | cons a w =>
      obtain ⟨p,t,j,e⟩ := hs
      have h := decode_differences a w
      change differences a w = _ at e
      rw [e,decode_runs] at h
      exact .inr ⟨a,p,t,j,h.symm⟩

private theorem mask_injective_map {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (hf : ∀ x y, f x = f y → x = y) (w : List α) :
    changeMask (w.map f) = changeMask w := by
  have aux (a : α) (v : List α) : differences (f a) (v.map f) = differences a v := by
    induction v generalizing a with
    | nil => rfl
    | cons b v ih =>
      have eqb : (f b != f a) = (b != a) := by
        by_cases e : b = a
        · simp [e]
        · have e' : f b ≠ f a := fun k => e (hf _ _ k)
          exact (bne_iff_ne.mpr e').trans (bne_iff_ne.mpr e).symm
      simp [differences,eqb,ih]
  cases w with
  | nil => rfl
  | cons a v => exact aux a v

private theorem constant_mask {α : Type} [DecidableEq α] (a : α) (n : Nat) :
    IntervalMask (changeMask (replicate n a)) := by
  have aux (k : Nat) : differences a (replicate k a) = replicate k false := by
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ,differences,ih]
  cases n with
  | zero => exact ⟨0,0,0,rfl⟩
  | succ n => exact ⟨n,0,0,by simp [List.replicate_succ,changeMask,aux]⟩

/-- The paper's main theorem stated on the letters and actual boundaries of w. -/
theorem forced_iff_interval {α : Type} [DecidableEq α] [Nonempty α] {r : Nat}
    (hr : 0 < r) (w : List α) : Forced r w ↔ AtMostTwo w ∧ IntervalMask (changeMask w) := by
  constructor
  · intro hw
    obtain ⟨f,v,hn,rfl⟩ := (forced_general hr _).mp hw
    constructor
    · refine ⟨f false,f true,?_⟩
      intro x hx
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hx
      cases b <;> simp
    · by_cases eq : f false = f true
      · have e : v.map f = replicate v.length (f false) := by
          apply List.eq_replicate_iff.mpr
          refine ⟨by simp,?_⟩
          intro x hx
          obtain ⟨b,_,rfl⟩ := List.mem_map.mp hx
          cases b <;> simp_all
        rw [e]
        exact constant_mask _ _
      · have inj : ∀ x y, f x = f y → x = y := by
          intro x y e
          cases x <;> cases y <;> simp_all
        rw [mask_injective_map f inj]
        exact (normal_iff_mask v).mp hn
  · rintro ⟨⟨a,b,support⟩,hm⟩
    let enc := fun x => decide (x ≠ a)
    let dec := palette a b
    have recover : (w.map enc).map dec = w := by
      rw [List.map_map]
      apply Eq.trans _ (List.map_id w)
      apply List.map_congr_left
      intro x hx
      rcases support x hx with e | e
      · simp [Function.comp_def,enc,dec,palette,e]
      · by_cases ex : x = a <;> simp [Function.comp_def,enc,dec,palette,ex] <;> simp_all
    apply (forced_general hr w).mpr
    refine ⟨dec,w.map enc,(normal_iff_mask _).mpr ?_,recover⟩
    by_cases eq : a = b
    · have e : w.map enc = replicate w.length false := by
        apply List.eq_replicate_iff.mpr
        refine ⟨by simp,?_⟩
        intro x hx
        obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hx
        have ec : c = a := (support c hc).elim id (fun eb => eb.trans eq.symm)
        simp [ec,enc]
      rw [e]
      exact constant_mask _ _
    · have inj : ∀ x y, dec x = dec y → x = y := by
        intro x y e
        cases x <;> cases y <;> simp_all [dec,palette]
      rw [← mask_injective_map dec inj, recover]
      exact hm

#print axioms forced_iff_interval
#print axioms forced_iff_protected
#print axioms forced_iff_no_obstruction
#print axioms forced_general
#print axioms avoidance_code
#print axioms binary_threshold
#print axioms larger_alphabet_threshold
#print axioms catalog_spec
#print axioms catalog_unique
#print axioms catalog_length
#print axioms palette_spec
#print axioms palette_unique
#print axioms palette_length

end ForcedShadows

