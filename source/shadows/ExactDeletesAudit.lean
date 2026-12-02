import ForcedShadows

/- An independent semantic check. Codebooks live on a fixed-length type.
The relation below counts the number of dropped positions explicitly. -/
namespace ExactDeletesAudit
open List ForcedShadows

inductive Deletes {α : Type} : Nat → List α → List α → Prop where
  | empty : Deletes 0 [] []
  | keep {r x y} (a : α) : Deletes r x y → Deletes r (a::x) (a::y)
  | drop {r x y} (a : α) : Deletes r x y → Deletes (r+1) (a::x) y

theorem deletes_iff {α : Type} {x y : List α} {r : Nat} :
    Deletes r x y ↔ y <+ x ∧ x.length = y.length + r := by
  constructor
  · intro h
    induction h with
    | empty => exact ⟨.refl _, rfl⟩
    | keep a _ ih => exact ⟨ih.1.cons₂ a, by simp [ih.2]; omega⟩
    | drop a _ ih => exact ⟨ih.1.cons a, by simp [ih.2]; omega⟩
  · rintro ⟨hs,hl⟩
    induction hs generalizing r with
    | slnil =>
      have hr : r = 0 := by simpa using hl.symm
      subst r
      exact .empty
    | cons a h ih =>
      cases r with
      | zero =>
        have := h.length_le
        simp only [List.length_cons,Nat.add_zero] at hl
        omega
      | succ r =>
        exact .drop a (ih (by simp only [List.length_cons] at hl; omega))
    | cons₂ a _ ih =>
      exact .keep a (ih (by simp only [List.length_cons] at hl; omega))

abbrev Layer (α : Type) (n : Nat) := {w : List α // w.length = n}

def LiteralForced {α : Type} (r : Nat) (w : List α) : Prop :=
  ∀ C : Layer α (w.length + r) → Prop,
    (∀ z : Layer α ((w.length + r) + r), ∃ c, C c ∧ Deletes r z.val c.val) →
    ∃ c, C c ∧ Deletes r c.val w

theorem literal_iff {α : Type} (r : Nat) (w : List α) :
    LiteralForced r w ↔ Forced r w := by
  constructor
  · intro lit C hc
    obtain ⟨c,hm,hd⟩ := lit (fun c => C c.val) (by
      intro z
      obtain ⟨v,hv,hl,hs⟩ := hc z.val (by have := z.property; omega)
      exact ⟨⟨v,hl⟩,hv,deletes_iff.mpr ⟨hs,by
        change z.val.length = v.length + r
        have := z.property
        omega⟩⟩)
    exact ⟨c.val,hm,c.property,(deletes_iff.mp hd).1⟩
  · intro orig C hc
    let P := fun v : List α => ∃ h : v.length = w.length+r, C ⟨v,h⟩
    have cover : InsertionCover w.length r P := by
      intro z hlen
      obtain ⟨c,hm,hd⟩ := hc ⟨z,by omega⟩
      exact ⟨c.val,⟨c.property,hm⟩,c.property,(deletes_iff.mp hd).1⟩
    obtain ⟨c,⟨hl,hm⟩,_,hs⟩ := orig P cover
    exact ⟨⟨c,hl⟩,hm,deletes_iff.mpr ⟨hs,hl⟩⟩

theorem audited_classification {α : Type} [DecidableEq α] [Nonempty α]
    {r : Nat} (hr : 0 < r) (w : List α) :
    LiteralForced r w ↔ AtMostTwo w ∧ IntervalMask (changeMask w) :=
  (literal_iff r w).trans (forced_iff_interval hr w)

/-- The positive-radius hypothesis matters: at radius zero all words are forced. -/
theorem radius_zero {α : Type} (w : List α) : LiteralForced 0 w := by
  intro C cover
  obtain ⟨c,hm,hd⟩ := cover ⟨w,by simp⟩
  have h := deletes_iff.mp hd
  have eqn : c.val = w := h.1.eq_of_length (by simpa only [Nat.add_zero] using c.property)
  exact ⟨c,hm,deletes_iff.mpr ⟨by simp [eqn],by simp [eqn]⟩⟩

theorem empty_forced {α : Type} [Nonempty α] (r : Nat) : LiteralForced r ([] : List α) := by
  apply (literal_iff r []).mpr
  apply (forced_iff_protected r []).mpr
  exact ⟨replicate (2*r) (Classical.choice ‹Nonempty α›),by simp,fun d _ _ => List.nil_sublist d⟩

theorem unary_full {α : Type} [Nonempty α] [Subsingleton α] (m r : Nat)
    (C : List α → Prop) (hc : InsertionCover m r C) : DeletionCover m r C := by
  let a : α := Classical.choice ‹Nonempty α›
  have constant (xs : List α) : xs = replicate xs.length a :=
    List.eq_replicate_iff.mpr ⟨rfl,fun x _ => Subsingleton.elim x a⟩
  intro w hw
  obtain ⟨c,hm,hl,_⟩ := hc (replicate (m+2*r) a) (by simp)
  refine ⟨c,hm,hl,?_⟩
  rw [constant w,constant c,hw,hl,List.replicate_sublist_replicate]
  omega

/-- For any positive radius, a code whose words end in b deletion-covers
every target but cannot insertion-cover the constant host in a distinct letter. -/
theorem reverse_counterexample {α : Type} (a b : α) (hne : a ≠ b) (r m : Nat) (hr : 0 < r) :
    ∃ C : List α → Prop, DeletionCover m r C ∧ ¬ InsertionCover m r C := by
  let C := fun v : List α => ∃ y : List α, y.length = m ∧ v = y ++ replicate r b
  refine ⟨C, ?_, ?_⟩
  · intro w hw
    exact ⟨w ++ replicate r b,⟨w,hw,rfl⟩,by simp [hw],List.sublist_append_left ..⟩
  · intro hc
    obtain ⟨_,⟨y,_,rfl⟩,_,hs⟩ := hc (replicate (m+2*r) a) (by simp)
    have hb : b ∈ y ++ replicate r b := by simp [List.mem_replicate, Nat.ne_of_gt hr]
    have ea := List.eq_of_mem_replicate (hs.subset hb)
    exact hne ea.symm

#print axioms audited_classification
#print axioms radius_zero
#print axioms empty_forced
#print axioms unary_full
#print axioms reverse_counterexample
#print axioms ForcedShadows.protected_factor
end ExactDeletesAudit
