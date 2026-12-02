import Std

/-!
# Forced deletion descendants of insertion covers

Companion proof for 梁家聪, “Which deletion descendants are forced by
insertion covering?” Only Lean's standard distribution is needed.
Lists record letters in reading order.
-/

namespace ForcedDescendants
open List
abbrev Word := List Bool

/-- Every result of at most `r` deletions from `w` contains `u`. -/
def Robust (r : Nat) (u w : List α) : Prop :=
  ∀ v, v.Sublist w → w.length ≤ v.length + r → u.Sublist v

def Feasible (r : Nat) (u : List α) : Prop :=
  ∃ w, w.length = u.length + 2*r ∧ Robust r u w

def InsertionCover (C : List α → Prop) (n r : Nat) : Prop :=
  (∀ c, C c → c.length = n) ∧
  ∀ w, w.length = n+r → ∃ c, C c ∧ c.Sublist w

/-- A descendant of a codeword of every insertion cover at this length. -/
def Forced (r : Nat) (u : List α) : Prop :=
  ∀ C, InsertionCover C (u.length+r) r → ∃ c, C c ∧ u.Sublist c

theorem avoiding_cover {r : Nat} {u : List α} (hn : ¬Feasible r u) :
    InsertionCover (fun c => c.length = u.length+r ∧ ¬u.Sublist c) (u.length+r) r := by
  refine ⟨fun _ hc => hc.1, ?_⟩
  intro w hw
  have bad : ¬Robust r u w := fun hrob => hn ⟨w, by omega, hrob⟩
  simp only [Robust, Classical.not_forall, Classical.not_imp] at bad
  obtain ⟨v, hv, hl, hno⟩ := bad
  let c := v.take (u.length+r)
  have hcv : c.Sublist v := List.take_sublist _ _
  exact ⟨c, ⟨by simp [c]; omega, fun huc => hno (huc.trans hcv)⟩, hcv.trans hv⟩

theorem forced_iff_feasible (r : Nat) (u : List α) : Forced r u ↔ Feasible r u := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    obtain ⟨c, hc, hu⟩ := h _ (avoiding_cover hn)
    exact hc.2 hu
  · rintro ⟨w, hw, hr⟩ C hc
    obtain ⟨c, hC, hsub⟩ := hc.2 w (by omega)
    exact ⟨c, hC, hr c hsub (by have := hc.1 c hC; omega)⟩

private theorem interpolate {x y : Word} (h : x.Sublist y) (n : Nat)
    (hx : x.length ≤ n) (hy : n ≤ y.length) :
    ∃ z, x.Sublist z ∧ z.Sublist y ∧ z.length = n := by
  induction h generalizing n with
  | slnil => exact ⟨[], .refl _, .refl _, by simp_all⟩
  | @cons l t a h ih =>
    by_cases hn : n ≤ t.length
    · obtain ⟨z, hz, ht, he⟩ := ih n hx hn
      exact ⟨z, hz, ht.cons _, he⟩
    · exact ⟨a::t, h.cons _, .refl _, by simp_all; omega⟩
  | @cons₂ l t a h ih =>
    obtain ⟨z, hl, ht, he⟩ := ih (n-1) (by simp_all; omega) (by simp_all; omega)
    exact ⟨a::z, hl.cons₂ _, ht.cons₂ _, by simp_all; omega⟩

/-- Intersect two selected sets of positions in a common host. -/
private theorem overlap {x w : Word} (hx : x.Sublist w) {y : Word} (hy : y.Sublist w) :
    ∃ z : Word, z.Sublist x ∧ z.Sublist y ∧ x.length + y.length ≤ w.length + z.length := by
  induction hx generalizing y with
  | slnil => cases hy; exact ⟨[], .refl _, .refl _, by decide⟩
  | @cons l t a h ih =>
    cases hy with
    | cons _ hy =>
      obtain ⟨z, p, q, d⟩ := ih hy
      exact ⟨z, p, q, by simp; omega⟩
    | cons₂ _ hy =>
      obtain ⟨z, p, q, d⟩ := ih hy
      exact ⟨z, p, q.cons _, by simp; omega⟩
  | @cons₂ l t a h ih =>
    cases hy with
    | cons _ hy =>
      obtain ⟨z, p, q, d⟩ := ih hy
      exact ⟨z, p.cons _, q, by simp; omega⟩
    | cons₂ _ hy =>
      obtain ⟨z, p, q, d⟩ := ih hy
      exact ⟨a::z, p.cons₂ _, q.cons₂ _, by simp; omega⟩

theorem robust_comp {u v w : Word} {r s : Nat} (h : Robust r u v) (g : Robust s v w) :
    Robust (r+s) u w := by
  intro c hc hl
  obtain ⟨d, hcd, hdw, hlen⟩ := interpolate hc (min w.length (c.length+r))
    (by have := hc.length_le; omega) (by omega)
  have hvd := g d hdw (by omega)
  obtain ⟨e, hev, hec, hsize⟩ := overlap hvd hcd
  exact (h e hev (by omega)).trans hec

theorem robust_reverse {u w : Word} {r : Nat} (h : Robust r u w) :
    Robust r u.reverse w.reverse := by
  intro c hc hl
  have hr := h c.reverse (by simpa using hc.reverse) (by simpa using hl)
  simpa using hr.reverse

private theorem feasible_reverse {u : Word} {r : Nat} (h : Feasible r u) :
    Feasible r u.reverse := by
  obtain ⟨w, hw, hr⟩ := h
  exact ⟨w.reverse, by simpa using hw, robust_reverse hr⟩

private theorem feasible_tail {a : Bool} {u : Word} {r : Nat} (h : Feasible r (a::u)) :
    Feasible r u := by
  obtain ⟨w, hw, hr⟩ := h
  cases w with
  | nil => simp at hw; omega
  | cons b w =>
    refine ⟨w, by simp_all; omega, ?_⟩
    intro v hv hl
    exact (hr (b::v) (hv.cons₂ _) (by simp; omega)).of_cons_cons

private theorem feasible_suffix (p : Word) {v : Word} {r : Nat} :
    Feasible r (p++v) → Feasible r v := by
  induction p with
  | nil => exact id
  | cons a p ih => exact fun h => ih (feasible_tail h)

theorem feasible_factor (p s : Word) {u : Word} {r : Nat} (h : Feasible r (p++u++s)) :
    Feasible r u := by
  have hr := feasible_reverse (feasible_suffix p (by simpa [List.append_assoc] using h) :
    Feasible r (u++s))
  have h' := feasible_suffix s.reverse (by simpa using hr : Feasible r (s.reverse++u.reverse))
  simpa using feasible_reverse h'

/-- A single robustness step survives duplication of the leading letter. -/
private theorem guard_prepend {a : Bool} {u t : Word} (h : Robust 1 u (a::t)) :
    Robust 1 (a::u) (a::a::t) := by
  intro v hv hl
  cases hv with
  | cons _ hv =>
    have he := hv.eq_of_length_le (by simp_all <;> omega)
    subst v
    exact (h t (sublist_cons_self _ _) (by simp)).cons₂ _
  | cons₂ _ hv => exact (h _ hv (by simp_all <;> omega)).cons₂ _

/-- Alternating for `d` changes, with `j` extra copies of the final letter. -/
def core (a : Bool) (j : Nat) : Nat → Word
  | 0 => replicate (j+1) a
  | d+1 => a :: core (!a) j d

private theorem core_head (a : Bool) (j d : Nat) : ∃ t, core a j d = a::t := by
  cases d <;> simp [core, List.replicate_succ]

private theorem core_length (a : Bool) (j d : Nat) : (core a j d).length = j+1+d := by
  induction d generalizing a with
  | zero => simp [core]
  | succ d ih => simp [core, ih, Nat.add_assoc]

private theorem copy_loss (a : Bool) {v w : Word} (h : v.Sublist w) :
    w.count a + v.length ≤ v.count a + w.length := by
  induction h with
  | slnil => simp
  | cons b h ih => by_cases hb : b=a <;> simp_all <;> omega
  | cons₂ b h ih => by_cases hb : b=a <;> simp_all <;> omega

private theorem core_step (a : Bool) (j d : Nat) :
    Robust 1 (core a j d) (core a j (d+2)) := by
  induction d generalizing a with
  | zero =>
    intro v hv hl
    apply List.le_count_iff_replicate_sublist.mp
    have hcount := copy_loss a hv
    cases a <;> simp [core] at hl hcount <;> omega
  | succ d ih =>
    intro v hv hl
    change v.Sublist (a :: core (!a) j (d+2)) at hv
    cases hv with
    | cons _ hv =>
      have he := hv.eq_of_length_le (by simp_all [core_length] <;> omega)
      subst v
      simp only [core, Bool.not_not]
      exact sublist_cons_self _ _
    | cons₂ _ hv =>
      exact (ih (!a) _ hv (by simp_all [core_length] <;> omega)).cons₂ _

private theorem pad_step (a : Bool) (i j d : Nat) :
    Robust 1 (replicate i a ++ core a j d) (replicate i a ++ core a j (d+2)) := by
  induction i with
  | zero => simpa using core_step a j d
  | succ i ih =>
    obtain ⟨v, hv⟩ : ∃ v, replicate i a ++ core a j (d+2) = a::v := by
      cases i <;> simp [core, List.replicate_succ]
    rw [List.replicate_succ, List.cons_append, List.cons_append, hv]
    exact guard_prepend (by simpa [hv] using ih)

theorem padded_feasible (r : Nat) (a : Bool) (i j d : Nat) :
    Feasible r (replicate i a ++ core a j d) := by
  let tower := fun k => replicate i a ++ core a j (d+2*k)
  have h (k : Nat) : Robust k (replicate i a ++ core a j d) (tower k) := by
    induction k with
    | zero =>
      intro c hc hl
      have he := hc.eq_of_length_le (by omega)
      simp [he, tower]
    | succ k ih =>
      apply robust_comp ih
      simpa [tower, Nat.mul_succ, Nat.add_assoc] using pad_step a i j (d+2*k)
  exact ⟨tower r, by simp [tower, core_length]; omega, h r⟩

private theorem erase_copies [DecidableEq α] (a : α) (r : Nat) (w : List α) :
    ∃ v : List α, v.Sublist w ∧ w.length ≤ v.length+r ∧ v.count a = w.count a-r := by
  induction w generalizing r with
  | nil => exact ⟨[], .refl _, by simp, by simp⟩
  | cons b t ih =>
    cases r with
    | zero => exact ⟨_, .refl _, by simp, by simp⟩
    | succ r =>
      by_cases hba : b=a
      · subst b
        obtain ⟨v, hv, hl, hc⟩ := ih r
        exact ⟨v, hv.cons _, by simp; omega, by simp [hc]⟩
      · obtain ⟨v, hv, hl, hc⟩ := ih (r+1)
        exact ⟨b::v, hv.cons₂ _, by simp; omega, by simpa [hba] using hc⟩

theorem robust_count [DecidableEq α] {u w : List α} {r : Nat} (h : Robust r u w) (a : α)
    (ha : 0 < u.count a) : u.count a + r ≤ w.count a := by
  obtain ⟨v, hv, hl, he⟩ := erase_copies a r w
  have := (h v hv hl).count_le a
  omega

private theorem count_pair (a : Bool) (w : Word) :
    w.count a + w.count (!a) = w.length := by
  induction w with
  | nil => simp
  | cons b t ih => cases a <;> cases b <;> simp_all <;> omega

private theorem split_first (a : Bool) (w : Word) (hw : 0 < w.count a) :
    ∃ i t, w = replicate i (!a) ++ a::t := by
  induction w with
  | nil => simp at hw
  | cons b t ih =>
    by_cases hb : b=a
    · subst b; exact ⟨0,t,rfl⟩
    · obtain ⟨i,s,hs⟩ := ih (by simpa [hb] using hw)
      have he : b=(!a) := by cases a <;> cases b <;> simp_all
      exact ⟨i+1,s,by simp [List.replicate_succ, ← hs, he]⟩

private theorem strip_front (a : Bool) (i : Nat) {t v : Word}
    (h : (a::t).Sublist (replicate i (!a) ++ v)) : (a::t).Sublist v := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    apply ih
    rw [List.replicate_succ, List.cons_append, List.sublist_cons_iff] at h
    rcases h with h | ⟨s, he, _⟩
    · exact h
    · cases a <;> simp at he

def block (a : Bool) (k : Nat) : Word := a :: (replicate k (!a) ++ [a])

private theorem block_reverse (a : Bool) (k : Nat) :
    (block a k).reverse = block a k := by simp [block]

private theorem block_counts (a : Bool) (k : Nat) :
    (block a k).count a = 2 ∧ (block a k).count (!a) = k := by
  cases a <;> simp [block, List.count_replicate]

private theorem first_gap {a : Bool} {k i j b : Nat}
    (h : (block a k).Sublist (replicate i (!a) ++ (block a j ++ replicate b (!a)))) :
    k ≤ j := by
  have h1 : (block a k).Sublist (block a j ++ replicate b (!a)) := strip_front a i h
  have h2 : (block a k).Sublist (replicate b (!a) ++ block a j) := by
    simpa [block_reverse] using h1.reverse
  have h3 : (block a k).Sublist (block a j) := strip_front a b h2
  have := h3.length_le
  simp [block] at this
  omega

theorem block_infeasible (a : Bool) (k r : Nat) (hk : 2 ≤ k) (hr : 0 < r) :
    ¬ Feasible r (block a k) := by
  rintro ⟨w, hw, h⟩
  obtain ⟨hcA, hcB⟩ := block_counts a k
  have loA : 2+r ≤ w.count a := by
    simpa [hcA] using robust_count h a (by omega)
  have loB : k+r ≤ w.count (!a) := by
    simpa [hcB] using robust_count h (!a) (by omega)
  have hsum := count_pair a w
  simp only [block, List.length_cons, List.length_append, List.length_replicate,
    List.length_nil] at hw
  have eqA : w.count a = 2+r := by omega
  have eqB : w.count (!a) = k+r := by omega
  obtain ⟨i,t,hwt⟩ := split_first a w (by omega)
  have tcount : t.count a + 1 = 2+r := by
    rw [hwt] at eqA
    cases a <;> simpa [List.count_replicate] using eqA
  obtain ⟨j,s,hts⟩ := split_first a t (by omega)
  have tailA : s.count a = r := by
    cases a <;> simp_all [List.count_replicate] <;> omega
  have tailB : i + j + s.count (!a) = k+r := by
    cases a <;> simp_all [List.count_replicate] <;> omega
  have kept : (replicate (s.count (!a)) (!a)).Sublist s :=
    List.le_count_iff_replicate_sublist.mp (Nat.le_refl _)
  have sub : (replicate i (!a) ++ (block a j ++ replicate (s.count (!a)) (!a))).Sublist w := by
    rw [hwt, hts]
    simpa [block, List.append_assoc] using
      ((((kept.cons₂ a).append_left (replicate j (!a))).cons₂ a).append_left (replicate i (!a)))
  have gap : k ≤ j := first_gap (h _ sub (by
    have := count_pair a s
    simp [block, hwt, hts] <;> omega))
  have htail : Robust (r-1) (block a k) (a::s) := by
    intro v hv hl
    have hsub : (replicate i (!a) ++ (replicate j (!a) ++ v)).Sublist w := by
      rw [hwt, hts]
      exact (((hv.append_left _).cons a).append_left _)
    have he := h _ hsub (by simp [hwt, hts] at * <;> omega)
    exact strip_front a j (strip_front a i he)
  have loTail := robust_count htail (!a) (by omega)
  cases a <;> simp_all <;> omega

/-- Run profiles store run lengths minus one. All actual run lengths are positive. -/
def runs (a : Bool) : List Nat → Word
  | [] => []
  | i::t => replicate (i+1) a ++ runs (!a) t

def interiorTail : List Nat → Prop
  | [] | [_] => True
  | i::j::t => i=0 ∧ interiorTail (j::t)

def Thin : List Nat → Prop
  | [] => True
  | _::t => interiorTail t

private theorem tail_core (a : Bool) {t : List Nat} (hn : t ≠ []) (h : interiorTail t) :
    ∃ j d, runs a t = core a j d := by
  induction t generalizing a with
  | nil => contradiction
  | cons i t ih =>
    cases t with
    | nil => exact ⟨i,0,by simp [runs, core]⟩
    | cons k t =>
      obtain ⟨hi, hh⟩ := h
      obtain ⟨j,d,hd⟩ := ih (!a) (by simp) hh
      exact ⟨j,d+1,by simp [hi, runs, core, ← hd]⟩

private theorem thin_feasible (a : Bool) (p : List Nat) (r : Nat) (h : Thin p) :
    Feasible r (runs a p) := by
  cases p with
  | nil => exact ⟨replicate (2*r) a, by simp [runs], fun _ _ _ => List.nil_sublist _⟩
  | cons i t =>
    cases t with
    | nil => simpa [runs, core] using padded_feasible r a 0 i 0
    | cons k t =>
      obtain ⟨j,d,hd⟩ := tail_core (!a) (by simp) h
      have he : runs a (i::k::t) = replicate i a ++ core a j (d+1) := by
        change replicate (i+1) a ++ runs (!a) (k::t) = _
        rw [List.replicate_succ', List.append_assoc, hd]
        rfl
      rw [he]
      exact padded_feasible r a i j (d+1)

private theorem feasible_thin (a : Bool) (p : List Nat) (r : Nat) (hr : 0<r)
    (h : Feasible r (runs a p)) : Thin p := by
  induction p generalizing a with
  | nil => trivial
  | cons i t ih =>
    cases t with
    | nil => trivial
    | cons j t =>
      cases t with
      | nil => trivial
      | cons k t =>
        have ht := ih (!a) (feasible_suffix (replicate (i+1) a) h)
        refine ⟨?_, ht⟩
        apply Classical.byContradiction
        intro hj
        have he : runs a (i::j::k::t) =
            replicate i a ++ block a (j+1) ++ (replicate k a ++ runs (!a) t) := by
          simp only [runs, Bool.not_not, block]
          rw [List.replicate_succ' (n := i), List.replicate_succ (n := k)]
          simp [List.append_assoc]
        rw [he] at h
        exact block_infeasible a (j+1) r (by omega) hr (feasible_factor _ _ h)

/-- Main theorem. For each positive radius this is a classification for all codebooks. -/
theorem forced_iff_thin (a : Bool) (p : List Nat) (r : Nat) (hr : 0 < r) :
    Forced r (runs a p) ↔ Thin p :=
  (forced_iff_feasible r _).trans ⟨feasible_thin a p r hr, thin_feasible a p r⟩

/-- The representation used in the main theorem covers every binary list. -/
theorem run_representation (w : Word) : ∃ a p, w = runs a p := by
  induction w with
  | nil => exact ⟨false,[],rfl⟩
  | cons b w ih =>
    obtain ⟨a,p,h⟩ := ih
    cases p with
    | nil => exact ⟨b,[0],by simp [h, runs]⟩
    | cons i t =>
      by_cases hb : b=a
      · subst b
        exact ⟨a,(i+1)::t,by simp only [h, runs, List.replicate_succ (n := i+1), List.cons_append]⟩
      · have he : (!b)=a := by cases a <;> cases b <;> simp_all
        exact ⟨b,0::i::t,by simp [runs, he, h]⟩

theorem all_words (w : Word) (r : Nat) (hr : 0 < r) :
    Forced r w ↔ ∃ a p, w = runs a p ∧ Thin p := by
  constructor
  · intro h
    obtain ⟨a,p,he⟩ := run_representation w
    exact ⟨a,p,he, (forced_iff_thin a p r hr).1 (he ▸ h)⟩
  · rintro ⟨a,p,rfl,h⟩
    exact (forced_iff_thin a p r hr).2 h

theorem feasible_map (f : α → β) {w : List α} {r : Nat} (h : Feasible r w) :
    Feasible r (w.map f) := by
  obtain ⟨v, hl, hv⟩ := h
  refine ⟨v.map f, by simpa using hl, ?_⟩
  intro c hc hlen
  obtain ⟨d, hd, rfl⟩ := List.sublist_map_iff.mp hc
  exact (hv d hd (by simpa using hlen)).map f

private theorem count_four [DecidableEq α] (a b c : α) (hab : a≠b)
    (hac : a≠c) (hbc : b≠c) (w : List α) :
    w.count a + w.count b + w.count c +
      w.countP (fun x => decide (x≠a ∧ x≠b ∧ x≠c)) = w.length := by
  induction w with
  | nil => simp
  | cons x w ih =>
    by_cases ha : x=a <;> by_cases hb : x=b <;> by_cases hc : x=c <;>
      simp_all [List.countP_cons, List.count_cons] <;> omega

theorem three_symbols_infeasible [DecidableEq α] {u : List α} {r : Nat} (hr : 0<r)
    (a b c : α) (ha : a∈u) (hb : b∈u) (hc : c∈u) (hab : a≠b) (hac : a≠c) (hbc : b≠c) :
    ¬Feasible r u := by
  rintro ⟨w, hw, h⟩
  have hA := robust_count h a (List.count_pos_iff.mpr ha)
  have hB := robust_count h b (List.count_pos_iff.mpr hb)
  have hC := robust_count h c (List.count_pos_iff.mpr hc)
  have hs := h w (.refl _) (by omega)
  have ho := @List.Sublist.countP_le _ (fun x : α => decide (x≠a ∧ x≠b ∧ x≠c)) _ _ hs
  have hl := count_four a b c hab hac hbc u
  have hu := count_four a b c hab hac hbc w
  omega

/-- `u` uses at most the two named letters, possibly only one of them. -/
private theorem two_letters [DecidableEq α] [Inhabited α] {u : List α} {r : Nat}
    (hr : 0<r) (h : Feasible r u) : ∃ a b : α, ∀ x ∈ u, x=a ∨ x=b := by
  cases u with
  | nil => exact ⟨default, default, by simp⟩
  | cons a t =>
    by_cases hex : ∃ b ∈ a::t, b≠a
    · obtain ⟨b,hb,hba⟩ := hex
      refine ⟨a,b,?_⟩
      intro x hx
      by_cases hxa : x=a
      · exact Or.inl hxa
      · right
        apply Classical.byContradiction
        intro hxb
        exact three_symbols_infeasible hr a b x (by simp) hb hx (Ne.symm hba)
          (Ne.symm hxa) (Ne.symm hxb) h
    · exact ⟨a,a, fun x hx => Or.inl (Classical.byContradiction fun hn => hex ⟨x,hx,hn⟩)⟩

/-- Arbitrary inhabited alphabet. The forced words are precisely letterwise
images of two-letter words all of whose interior runs have length one. -/
theorem alphabet_classification [DecidableEq α] [Inhabited α] (u : List α)
    (r : Nat) (hr : 0<r) :
    Forced r u ↔ ∃ (f : Bool → α) (a : Bool) (p : List Nat), u = (runs a p).map f ∧ Thin p := by
  constructor
  · intro hu
    have h := (forced_iff_feasible r u).mp hu
    obtain ⟨x,y,hs⟩ := two_letters hr h
    let code := fun z : α => decide (z≠x)
    let readBit := fun b : Bool => if b then y else x
    have he : (u.map code).map readBit = u := by
      rw [List.map_map]
      apply Eq.trans _ (List.map_id u)
      apply List.map_congr_left
      intro z hz
      rcases hs z hz with hzx | hzy
      · simp [Function.comp_def, code, readBit, hzx]
      · by_cases hyx : y=x <;> simp [Function.comp_def, code, readBit, hzy, hyx]
    have hbin := (forced_iff_feasible r _).mpr (feasible_map code h)
    obtain ⟨a,p,hp,ht⟩ := (all_words _ r hr).mp hbin
    exact ⟨readBit,a,p,by rw [← hp]; exact he.symm, ht⟩
  · rintro ⟨f,a,p,rfl,ht⟩
    exact (forced_iff_feasible r _).mpr (feasible_map f (thin_feasible a p r ht))

/-! A second description makes it possible to count the words themselves. -/
inductive State (α : Type u)
  | start | waiting (a : α) | zig (last other : α) | stopped (a : α) | dead

def advance [DecidableEq α] : State α → α → State α
  | .start, x => .waiting x
  | .waiting a, x => if x=a then .waiting a else .zig x a
  | .zig a b, x => if x=a then .stopped a else if x=b then .zig b a else .dead
  | .stopped a, x => if x=a then .stopped a else .dead
  | .dead, _ => .dead

def accept [DecidableEq α] (s : State α) : List α → Bool
  | [] => match s with | .dead => false | _ => true
  | x::xs => accept (advance s x) xs

@[simp] private theorem dead_read [DecidableEq α] (w : List α) :
    accept .dead w = false := by induction w <;> simp_all [accept, advance]

private theorem repeat_read [DecidableEq α] {s : State α} (a : α) (h : advance s a=s)
    (i : Nat) (t : List α) : accept s (replicate i a ++ t) = accept s t := by
  induction i with
  | zero => rfl
  | succ i ih => simpa [List.replicate_succ, accept, h] using ih

private theorem read_const [DecidableEq α] (a : α) (k : Nat) :
    accept .start (replicate k a) = true := by
  cases k with
  | zero => rfl
  | succ k =>
    simpa [List.replicate_succ, accept, advance] using
      repeat_read (s := .waiting a) a (by simp [advance]) k []

private theorem zig_runs [DecidableEq α] (f : Bool → α) (b : Bool) (p : List Nat)
    (hd : f b ≠ f (!b)) :
    accept (.zig (f (!b)) (f b)) ((runs b p).map f) = true ↔ interiorTail p := by
  induction p generalizing b with
  | nil => simp [accept,runs,interiorTail]
  | cons i t ih =>
    have hne : f (!b) ≠ f (!(!b)) := by simpa using Ne.symm hd
    have hstep := ih (!b) hne
    simp only [Bool.not_not] at hstep
    cases i with
    | zero =>
      simp only [runs, List.replicate_succ, List.replicate_zero, List.cons_append,
        List.nil_append, List.map_cons, accept, advance, hd, ↓reduceIte]
      cases t <;> simpa [interiorTail] using hstep
    | succ i =>
      simp only [runs, List.replicate_succ, List.cons_append, List.map_cons,
        List.map_append, List.map_replicate, accept, advance, hd, ↓reduceIte]
      rw [repeat_read _ (by simp [advance])]
      cases t with
      | nil => simp [runs, accept, interiorTail]
      | cons j t => simp [runs, List.replicate_succ, accept, advance, Ne.symm hd, interiorTail]

private theorem read_runs [DecidableEq α] (f : Bool → α) (b : Bool) (p : List Nat)
    (hd : f b ≠ f (!b)) : accept .start ((runs b p).map f) = true ↔ Thin p := by
  cases p with
  | nil => simp [accept,runs,Thin]
  | cons i t =>
    simp only [runs, List.replicate_succ, List.cons_append, List.map_cons,
      List.map_append, List.map_replicate, accept, advance]
    rw [repeat_read _ (by simp [advance])]
    cases t with
    | nil => simp [runs, accept, Thin, interiorTail]
    | cons j t =>
      have hne : f (!b) ≠ f (!(!b)) := by simpa using Ne.symm hd
      have h := zig_runs f (!b) (j::t) hne
      simpa [runs, List.replicate_succ, accept, advance, Ne.symm hd, Thin] using h

private theorem stop_support [DecidableEq α] (a : α) (w : List α)
    (h : accept (.stopped a) w = true) : ∀ x ∈ w, x=a := by
  induction w with
  | nil => simp
  | cons b t ih =>
    by_cases hb : b=a
    · subst b; simpa using ih (by simpa [accept,advance] using h)
    · simp [accept,advance,hb] at h

private theorem zig_support [DecidableEq α] (a b : α) (w : List α)
    (h : accept (.zig a b) w = true) : ∀ x ∈ w, x=a ∨ x=b := by
  induction w generalizing a b with
  | nil => simp
  | cons y t ih =>
    by_cases hya : y=a
    · subst y
      have hs := stop_support a t (by simpa [accept,advance] using h)
      intro x hx
      rcases List.mem_cons.mp hx with he | ht
      · exact Or.inl he
      · exact Or.inl (hs x ht)
    · by_cases hyb : y=b
      · subst y
        have hs := ih b a (by simpa [accept,advance,hya] using h)
        intro x hx
        rcases List.mem_cons.mp hx with he | ht
        · exact Or.inr he
        · exact (hs x ht).symm
      · simp [accept,advance,hya,hyb] at h

private theorem wait_support [DecidableEq α] (a : α) (w : List α)
    (h : accept (.waiting a) w = true) : ∃ b, ∀ x ∈ w, x=a ∨ x=b := by
  induction w with
  | nil => exact ⟨a, by simp⟩
  | cons y t ih =>
    by_cases hy : y=a
    · subst y
      obtain ⟨b,hb⟩ := ih (by simpa [accept,advance] using h)
      exact ⟨b,by simpa using hb⟩
    · have hs := zig_support y a t (by simpa [accept,advance,hy] using h)
      exact ⟨y, fun x hx => (List.mem_cons.mp hx).elim Or.inr (fun ht => (hs x ht).symm)⟩

private theorem map_constant {f : Bool → α} {b : Bool} (he : f b=f (!b)) (v : Word) :
    v.map f = replicate v.length (f b) := by
  induction v with
  | nil => rfl
  | cons x v ih => cases x <;> cases b <;> simp_all [List.replicate_succ]

theorem forced_iff_accept [DecidableEq α] [Inhabited α] (u : List α) (r : Nat) (hr : 0<r) :
    Forced r u ↔ accept .start u = true := by
  constructor
  · intro hu
    obtain ⟨f,b,p,rfl,ht⟩ := (alphabet_classification u r hr).mp hu
    by_cases he : f b=f (!b)
    · rw [map_constant he]; exact read_const _ _
    · exact (read_runs f b p he).mpr ht
  · intro h
    cases u with
    | nil => exact (alphabet_classification [] r hr).mpr ⟨fun _ => default,false,[],rfl,trivial⟩
    | cons a t =>
      obtain ⟨b,hb⟩ := wait_support a t h
      by_cases he : b=a
      · have ht : t = replicate t.length a := by
          have hc : t.count a=t.length := List.count_eq_length.mpr
            (fun x hx => ((hb x hx).elim id (fun e => e.trans he)).symm)
          simpa [hc] using (List.replicate_count_eq_of_count_eq_length hc).symm
        apply (alphabet_classification _ r hr).mpr
        exact ⟨fun _ => a,false,[t.length],by simpa [runs,List.replicate_succ] using ht, trivial⟩
      · let code := fun x : α => decide (x≠a)
        let f := fun bit : Bool => if bit then b else a
        have recover : ((a::t).map code).map f = a::t := by
          rw [List.map_map]
          apply Eq.trans _ (List.map_id _)
          apply List.map_congr_left
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · simp [f,code,Function.comp_def]
          · rcases hb x hx with rfl | rfl <;> simp [f,code,Function.comp_def,he]
        obtain ⟨s,p,hp⟩ := run_representation ((a::t).map code)
        rw [hp] at recover
        have hne : f s ≠ f (!s) := by cases s <;> simp [f,he,Ne.symm he]
        exact (alphabet_classification _ r hr).mpr
          ⟨f,s,p,recover.symm,(read_runs f s p hne).mp (recover ▸ h)⟩

def words (A : List α) : Nat → List (List α)
  | 0 => [[]]
  | n+1 => A.flatMap (fun a => (words A n).map (a :: ·))

private def ways [DecidableEq α] (A : List α) (s : State α) (n : Nat) :=
  (words A n).countP (accept s)

private theorem ways_succ [DecidableEq α] (A : List α) (s : State α) (n : Nat) :
    ways A s (n+1) = (A.map (fun x => ways A (advance s x) n)).sum := by
  simp [ways,words,List.countP_flatMap,Function.comp_def,accept]

private theorem sum_choice [DecidableEq α] (A : List α) (a : α) (yes no : Nat) :
    (A.map (fun x => if x=a then yes else no)).sum =
      A.count a * yes + A.countP (fun x => decide (x≠a)) * no := by
  induction A with
  | nil => simp
  | cons b t ih => by_cases hb : b=a <;> simp_all [Nat.add_mul] <;> omega

private theorem sum_both (A : List α) (f g : α → Nat) :
    (A.map (fun x => f x+g x)).sum = (A.map f).sum + (A.map g).sum := by
  induction A <;> simp_all <;> omega

private theorem complement_count [DecidableEq α] (A : List α) (a : α) :
    A.countP (fun x => decide (x≠a)) + A.count a = A.length := by
  induction A with
  | nil => simp
  | cons b t ih => by_cases h : b=a <;> simp_all <;> omega

theorem words_multiplicity [DecidableEq α] (A : List α) (exactlyOnce : ∀ a, A.count a=1)
    (w : List α) : (words A w.length).count w = 1 := by
  induction w with
  | nil => simp [words]
  | cons a t ih =>
    change (words A (t.length+1)).countP (fun v => v == a::t) = 1
    rw [words,List.countP_flatMap]
    have he (b : α) : ((words A t.length).map (b::·)).countP (fun v => v == a::t) =
        if b=a then 1 else 0 := by
      by_cases hb : b=a
      · subst b
        simpa [Function.comp_def,List.cons_beq_cons,List.count] using ih
      · simp [Function.comp_def,List.cons_beq_cons,hb]
    simp [Function.comp_def,he,sum_choice,exactlyOnce]

private def triangular : Nat → Nat
  | 0 => 0
  | n+1 => triangular n + (n+1)

private theorem twice_triangular (n : Nat) : 2*triangular n = n*(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    calc
      2*triangular (n+1) = n*(n+1) + 2*(n+1) := by rw [triangular,Nat.mul_add,ih]
      _ = (n+1)*(n+1+1) := by
        simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
        omega

private theorem dead_ways [DecidableEq α] (A : List α) (n : Nat) : ways A .dead n = 0 := by
  simp [ways, List.countP_eq_zero]

private theorem stop_ways [DecidableEq α] (A : List α) (exactlyOnce : ∀ a, A.count a=1)
    (a : α) (n : Nat) : ways A (.stopped a) n = 1 := by
  induction n with
  | zero => simp [ways,words,accept]
  | succ n ih =>
    rw [ways_succ]
    have he (x : α) : ways A (advance (.stopped a) x) n = if x=a then 1 else 0 := by
      by_cases hx : x=a <;> simp_all [advance,dead_ways]
    simp [he,sum_choice,exactlyOnce]

private theorem zig_ways [DecidableEq α] (A : List α) (exactlyOnce : ∀ a, A.count a=1)
    (a b : α) (hab : a≠b) (n : Nat) : ways A (.zig a b) n = n+1 := by
  induction n generalizing a b with
  | zero => simp [ways,words,accept]
  | succ n ih =>
    rw [ways_succ]
    have he (x : α) : ways A (advance (.zig a b) x) n =
        (if x=a then 1 else 0) + (if x=b then n+1 else 0) := by
      by_cases ha : x=a <;> by_cases hb : x=b <;>
        simp_all [advance,dead_ways,stop_ways A exactlyOnce,ih,Ne.symm hab]
    simp only [he,sum_both,sum_choice,exactlyOnce,Nat.one_mul,Nat.mul_zero,Nat.add_zero]
    omega

private theorem waiting_ways [DecidableEq α] (A : List α) (exactlyOnce : ∀ a, A.count a=1)
    (a : α) (n : Nat) : ways A (.waiting a) n = 1+(A.length-1)*triangular n := by
  induction n with
  | zero => simp [ways,words,accept,triangular]
  | succ n ih =>
    rw [ways_succ]
    have he (x : α) : ways A (advance (.waiting a) x) n =
        if x=a then 1+(A.length-1)*triangular n else n+1 := by
      by_cases hx : x=a <;> simp_all [advance,zig_ways A exactlyOnce]
    have hc : A.countP (fun x => decide (x≠a)) = A.length-1 := by
      have := complement_count A a
      rw [exactlyOnce] at this
      omega
    simp only [he,sum_choice,exactlyOnce,hc,triangular,Nat.mul_add,Nat.one_mul]
    omega

noncomputable def forcedTest [DecidableEq α] (r : Nat) (u : List α) : Bool :=
  @decide (Forced r u) (Classical.propDecidable _)

/-- Counts the semantic universal predicate on the full list of words.
Here the target length is `n+1` and the alphabet has size `A.length`. -/
theorem forced_count [DecidableEq α] [Inhabited α] (A : List α) (exactlyOnce : ∀ a, A.count a=1)
    (r n : Nat) (hr : 0<r) :
    (words A (n+1)).countP (forcedTest r) =
      A.length * (1+(A.length-1)*(n*(n+1)/2)) := by
  have he (u : List α) : forcedTest r u = accept .start u := by
    apply Bool.eq_iff_iff.mpr
    simpa [forcedTest] using forced_iff_accept u r hr
  rw [show (forcedTest r : List α → Bool) = accept .start from funext he]
  change ways A .start (n+1) = _
  rw [ways_succ]
  have ht := twice_triangular n
  have ht' : triangular n = n*(n+1)/2 := by omega
  simp [advance,waiting_ways A exactlyOnce,ht',List.map_const']

theorem forced_zero (u : List α) : Forced 0 u := by
  apply (forced_iff_feasible _ _).mpr
  refine ⟨u, by simp, ?_⟩
  intro v hv hl
  simp [hv.eq_of_length_le (by omega)]

theorem forced_empty [Inhabited α] (r : Nat) : Forced r ([] : List α) := by
  apply (forced_iff_feasible _ _).mpr
  exact ⟨replicate (2*r) default, by simp, fun _ _ _ => List.nil_sublist _⟩

theorem binary_threshold (r m : Nat) (hr : 0<r) :
    (∀ w : Word, w.length=m → Forced r w) ↔ m≤3 := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hm
    let t := replicate (m-4) false
    obtain hw := h (block false 2 ++ t) (by simp [block,t]; omega)
    have hf := (forced_iff_feasible r _).mp hw
    exact block_infeasible false 2 r (by decide) hr (feasible_factor [] t hf)
  · intro hm w hw
    apply (forced_iff_accept w r hr).mpr
    cases w with
    | nil => rfl
    | cons a w => cases w with
      | nil => rfl
      | cons b w => cases w with
        | nil => cases a <;> cases b <;> rfl
        | cons c w => cases w with
          | nil => cases a <;> cases b <;> cases c <;> rfl
          | cons d w => simp at hw; omega

theorem larger_alphabet_threshold [DecidableEq α] [Inhabited α] (a b c : α)
    (hab : a≠b) (hac : a≠c) (hbc : b≠c) (r m : Nat) (hr : 0<r) :
    (∀ w : List α, w.length=m → Forced r w) ↔ m≤2 := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hm
    let w := a::b::c::replicate (m-3) a
    have hw := h w (by simp [w]; omega)
    exact three_symbols_infeasible hr a b c (by simp [w]) (by simp [w]) (by simp [w])
      hab hac hbc ((forced_iff_feasible r _).mp hw)
  · intro hm w hw
    apply (forced_iff_accept w r hr).mpr
    cases w with
    | nil => rfl
    | cons x t => cases t with
      | nil => rfl
      | cons y t => cases t with
        | nil => by_cases h : y=x <;> simp [accept,advance,h]
        | cons z t => simp at hw; omega

/-! The first binary obstruction: the two exceptions cannot be missed together. -/
def pattern (b : Bool) : Word := [b,!b,!b,b]

def paired (a : Bool) : Nat → Word
  | 0 => []
  | k+1 => [a,!a] ++ paired (!a) k

private theorem paired_length (a : Bool) (k : Nat) : (paired a k).length = 2*k := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => simp [paired,ih]; omega

private def consume (p : Word) (x : Bool) : Word :=
  match p with | [] => [] | a::t => if a=x then t else p

private theorem consume_ok (p v : Word) (x : Bool) :
    p.Sublist (x::v) ↔ (consume p x).Sublist v := by
  cases p with
  | nil => simp [consume]
  | cons a t =>
    by_cases h : a=x
    · subst a; simp [consume,List.cons_sublist_cons]
    · simp [consume,h,List.sublist_cons_iff]

private def next (b : Bool) (i : Fin 5) (x : Bool) : Fin 5 :=
  if h : i.val<4 then
    if (pattern b)[i.val]? = some x then ⟨i.val+1, by omega⟩ else i
  else i

private def scan (b : Bool) (i : Fin 5) (s : Word) := s.foldl (next b) i

private theorem next_ok : ∀ (b x : Bool) (i : Fin 5),
    consume ((pattern b).drop i.val) x = (pattern b).drop (next b i x).val := by decide

private theorem scan_ok (b : Bool) (i : Fin 5) (s t : Word) :
    ((pattern b).drop i.val).Sublist (s++t) ↔ ((pattern b).drop (scan b i s).val).Sublist t := by
  induction s generalizing i with
  | nil => rfl
  | cons x s ih => rw [List.cons_append,consume_ok,next_ok]; exact ih _

/-- Extra letters still possible above one per source pair, conditional on
the two greedy matched-prefix lengths. The local certificate is checked below. -/
private def extra (a : Bool) (i j : Fin 5) : Nat :=
  if i.val≥3 ∨ j.val≥3 then 0
  else if a then (if i.val=2 ∧ j.val≥1 then 0 else 1)
  else (if j.val=2 ∧ i.val≥1 then 0 else 1)

private def pieces (a : Bool) : List Word := [[],[a],[!a],[a,!a]]

private theorem pieces_complete {a : Bool} {v : Word} (h : v.Sublist [a,!a]) :
    v ∈ pieces a := by
  simp only [List.sublist_cons_iff,List.sublist_nil] at h
  rcases h with ((rfl | ⟨t,rfl,rfl⟩) | ⟨t,rfl,(rfl | ⟨s,rfl,rfl⟩)⟩) <;> simp [pieces]

private theorem local_bound : ∀ (a : Bool) (i j : Fin 5), ∀ s ∈ pieces a,
    let i' := scan false i s
    let j' := scan true j s
    i'.val<4 → j'.val<4 → s.length + extra (!a) i' j' ≤ 1+extra a i j := by decide

private theorem live_index {b : Bool} {i : Fin 5} {s : Word}
    (h : ¬((pattern b).drop i.val).Sublist s) : i.val<4 := by
  by_cases hi : i.val<4
  · exact hi
  · have he : i.val=4 := by omega
    simp [he,pattern] at h

private theorem paired_bound (a : Bool) (k : Nat) (i j : Fin 5) (s : Word)
    (hs : s.Sublist (paired a k))
    (hu : ¬((pattern false).drop i.val).Sublist s)
    (hv : ¬((pattern true).drop j.val).Sublist s) :
    s.length ≤ k+extra a i j := by
  induction k generalizing a i j s with
  | zero => have hl := hs.length_le; simpa [paired] using (Nat.le_trans hl (Nat.zero_le _))
  | succ k ih =>
    change s.Sublist ([a,!a] ++ paired (!a) k) at hs
    obtain ⟨p,t,rfl,hp,ht⟩ := List.sublist_append_iff.mp hs
    have hu' := fun hh => hu ((scan_ok false i p t).mpr hh)
    have hv' := fun hh => hv ((scan_ok true j p t).mpr hh)
    have h1 := ih (!a) (scan false i p) (scan true j p) t ht hu' hv'
    have h2 := local_bound a i j p (pieces_complete hp) (live_index hu') (live_index hv')
    simp only [List.length_append]
    omega

theorem joint_witness (r : Nat) (s : Word) (h : s.Sublist (paired false (r+2)))
    (hl : r+4 ≤ s.length) : (pattern false).Sublist s ∨ (pattern true).Sublist s := by
  by_cases hu : (pattern false).Sublist s
  · exact Or.inl hu
  · right
    apply Classical.byContradiction
    intro hv
    have h' := paired_bound false (r+2) 0 0 s h (by simpa using hu) (by simpa using hv)
    have he : extra false 0 0 = 1 := rfl
    omega

def Descendant (C : Word → Prop) (u : Word) : Prop := ∃ c, C c ∧ u.Sublist c

theorem joint_cover (r : Nat) {C : Word → Prop} (h : InsertionCover C (4+r) r) :
    Descendant C (pattern false) ∨ Descendant C (pattern true) := by
  obtain ⟨c,hc,hs⟩ := h.2 (paired false (r+2)) (by rw [paired_length]; omega)
  rcases joint_witness r c hs (by have := h.1 c hc; omega) with h0 | h1
  · exact Or.inl ⟨c,hc,h0⟩
  · exact Or.inr ⟨c,hc,h1⟩

private theorem other_four (r : Nat) (hr : 0<r) (u : Word)
    (hu : u ∈ words [false,true] 4) (h0 : u ≠ pattern false) (h1 : u ≠ pattern true) :
    Forced r u := by
  apply (forced_iff_accept u r hr).mpr
  exact (show ∀ w ∈ words [false,true] 4,
      w ≠ pattern false → w ≠ pattern true → accept .start w = true by decide) u hu h0 h1

noncomputable def descTest (C : Word → Prop) (u : Word) : Bool :=
  @decide (Descendant C u) (Classical.propDecidable _)

def otherThan (b : Bool) (u : Word) : Bool := decide (u ≠ pattern b)

private theorem count_mono {l : List α} {p q : α → Bool}
    (h : ∀ x ∈ l, p x = true → q x = true) : l.countP p ≤ l.countP q := by
  induction l with
  | nil => simp
  | cons x t ih =>
    have ht := ih (fun a ha => h a (by simp [ha]))
    have hx := h x (by simp)
    cases hp : p x <;> cases hq : q x <;> simp_all [List.countP_cons] <;> omega

private theorem fifteen_of_one (r : Nat) (hr : 0<r) {C : Word → Prop}
    (h : InsertionCover C (4+r) r) (b : Bool) (hb : Descendant C (pattern (!b))) :
    15 ≤ (words [false,true] 4).countP (descTest C) := by
  have he : (words [false,true] 4).countP (otherThan b) = 15 := by cases b <;> decide
  rw [← he]
  apply count_mono
  intro u hu hx
  simp only [descTest,decide_eq_true_eq]
  have hne : u ≠ pattern b := by simpa [otherThan] using hx
  by_cases hp : u = pattern (!b)
  · simpa [hp] using hb
  · have h0 : u ≠ pattern false := by cases b <;> simp_all
    have h1 : u ≠ pattern true := by cases b <;> simp_all
    have hl := (show ∀ w ∈ words [false,true] 4, w.length=4 by decide) u hu
    exact other_four r hr u hu h0 h1 C (by simpa [hl] using h)

/-- The minimum four-bit deletion shadow of a binary insertion cover is 15. -/
theorem sharp_fifteen (r : Nat) (hr : 0<r) :
    (∀ C : Word → Prop, InsertionCover C (4+r) r →
      15 ≤ (words [false,true] 4).countP (descTest C)) ∧
    (∃ C : Word → Prop, InsertionCover C (4+r) r ∧
      (words [false,true] 4).countP (descTest C) = 15) := by
  have lower (C : Word → Prop) (h : InsertionCover C (4+r) r) :
      15 ≤ (words [false,true] 4).countP (descTest C) := by
    rcases joint_cover r h with h0 | h1
    · exact fifteen_of_one r hr h true h0
    · exact fifteen_of_one r hr h false h1
  refine ⟨lower,?_⟩
  let C := fun c : Word => c.length=4+r ∧ ¬(pattern false).Sublist c
  have h : InsertionCover C (4+r) r :=
    avoiding_cover (u := pattern false) (block_infeasible false 2 r (by decide) hr)
  refine ⟨C,h,Nat.le_antisymm ?_ (lower C h)⟩
  have he : (words [false,true] 4).countP (otherThan false) = 15 := by decide
  rw [← he]
  apply count_mono
  intro u _ hu
  obtain ⟨c,hc,hs⟩ : Descendant C u := by simpa [descTest] using hu
  simp only [otherThan,decide_eq_true_eq]
  intro heq
  exact hc.2 (heq ▸ hs)

#print axioms avoiding_cover
#print axioms forced_iff_feasible
#print axioms forced_iff_thin
#print axioms alphabet_classification
#print axioms forced_iff_accept
#print axioms words_multiplicity
#print axioms forced_count
#print axioms binary_threshold
#print axioms larger_alphabet_threshold
#print axioms joint_witness
#print axioms sharp_fifteen

end ForcedDescendants
