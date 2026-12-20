import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

open Finset

namespace RightLabels
variable {I : Type*} [DecidableEq I]

/-- Z is the all-zero cell of eligible right positions.
    A specifies the right positions that make a strict pair with a known left prime.
    The labels outside Z may be held fixed throughout. -/
theorem specify {Z A C : Finset I} {s : ℕ} (a : A ⊆ Z) (c : C ⊆ A) :
    (∃ T ⊆ Z, T.card = s ∧ T ∩ A = C) ↔
      C.card ≤ s ∧ s - C.card ≤ Z.card - A.card := by
  constructor
  · rintro ⟨T,t,rfl,rfl⟩
    have m := card_sdiff_add_card_inter T A
    have h : T \ A ⊆ Z \ A := by
      intro i hi
      obtain ⟨h1,h2⟩ := mem_sdiff.mp hi
      exact mem_sdiff.mpr ⟨t h1,h2⟩
    have w := card_le_card h
    rw [card_sdiff_of_subset a] at w
    omega
  · rintro ⟨cs,h⟩
    rw [← card_sdiff_of_subset a] at h
    obtain ⟨B,b,bcard⟩ := exists_subset_card_eq h
    have dis : Disjoint C B := by
      rw [disjoint_left]
      exact fun i hi hj => (mem_sdiff.mp (b hj)).2 (c hi)
    refine ⟨C ∪ B,?_,?_,?_⟩
    · intro i hi
      rcases mem_union.mp hi with v | v
      · exact a (c v)
      · exact (mem_sdiff.mp (b v)).1
    · rw [card_union_of_disjoint dis,bcard]
      omega
    · ext i
      constructor
      · intro hi
        obtain ⟨v,w⟩ := mem_inter.mp hi
        rcases mem_union.mp v with k | k
        · exact k
        · exact ((mem_sdiff.mp (b k)).2 w).elim
      · intro hi
        exact mem_inter.mpr ⟨mem_union.mpr (.inl hi),c hi⟩

theorem counts {Z A : Finset I} {s t : ℕ} (a : A ⊆ Z) (hs : s ≤ Z.card) :
    (∃ T ⊆ Z, T.card = s ∧ (T ∩ A).card = t) ↔
      A.card - (Z.card - s) ≤ t ∧ t ≤ min s A.card := by
  have ha := card_le_card a
  constructor
  · rintro ⟨T,hT,h1,rfl⟩
    have u : T ∩ A ⊆ A := inter_subset_right
    obtain ⟨l,r⟩ := (specify (s:=s) a u).mp ⟨T,hT,h1,rfl⟩
    have q := card_le_card u
    omega
  · rintro ⟨l,h⟩
    obtain ⟨C,c,c0⟩ := exists_subset_card_eq ((le_min_iff.mp h).2)
    obtain ⟨T,tz,t1,t2⟩ := (specify (s:=s) a c).mpr (by omega)
    exact ⟨T,tz,t1,by rw [t2,c0]⟩

theorem minimum {Z A S : Finset I} (a : A ⊆ Z) (s : S ⊆ Z) :
    (∃ T ⊆ Z, T.card = S.card ∧ (T ∩ A).card = A.card - (Z \ S).card) ∧
    (∀ T ⊆ Z, T.card = S.card → A.card - (Z \ S).card ≤ (T ∩ A).card) := by
  have sa := card_le_card a
  have sz := card_le_card s
  rw [card_sdiff_of_subset s]
  refine ⟨(counts a sz).mpr (by omega),?_⟩
  intro T t h
  exact ((counts (t:=(T ∩ A).card) a sz).mp ⟨T,t,h,rfl⟩).1

theorem all_force {Z A S : Finset I} (a : A ⊆ Z) (s : S ⊆ Z) :
    (∀ T ⊆ Z, T.card = S.card → 0 < (T ∩ A).card) ↔ (Z \ S).card < A.card := by
  obtain ⟨⟨T,t,h1,h2⟩,bound⟩ := minimum a s
  constructor
  · intro h
    have v := h T t h1
    omega
  · intro h U u v
    have w := bound U u v
    omega

#print axioms specify
#print axioms counts
#print axioms minimum
#print axioms all_force
end RightLabels
