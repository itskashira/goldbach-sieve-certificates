import CScore
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Coarse
open Finset
noncomputable section

def positions (m n : ℕ) (u : ℕ → ℤ) :=
  (range m).filter (fun i => i≤n ∧ n-i<m ∧ u i=1 ∧ u (n-i)=1)

theorem binary_count (m n : ℕ) (u : ℕ → ℤ) (h : ∀ i, u i = 0 ∨ u i = 1) :
    conv m n u u = ((positions m n u).card:ℤ) := by
  have t : ((positions m n u).card:ℤ) = ∑ _i ∈ positions m n u, (1:ℤ) := by simp
  rw [t,positions,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  rw [single_conv]
  by_cases a : i≤n ∧ n-i<m
  · rcases h i with e|e <;> rcases h (n-i) with f|f <;> simp [e,f,a.1,a.2]
  rw [ite_eq_right a,ite_eq_right (by tauto)]

theorem true_count (m n : ℕ) :
    conv m n good good = ((positions m n good).card:ℤ) :=
  binary_count m n good (by intro i;unfold good; split <;> simp)

theorem false_count (m n z : ℕ) :
    conv m n (loss z) (loss z) = ((positions m n (loss z)).card:ℤ) :=
  binary_count m n (loss z) (by intro i; rw [loss_bit]; split <;> simp)

def ordered (N : ℕ) :=
  (Icc 3 (N-3)).filter fun p => Nat.Prime p ∧ Nat.Prime (N-p)
def distinct (N : ℕ) := (ordered N).filter fun p => p<N-p

lemma good_iff (i : ℕ) : good i = 1 ↔ Nat.Prime (2*i+1) := by
  unfold good;split <;> simp_all

theorem ordered_count {m n : ℕ} (hi : n<m) :
    conv m n good good = ((ordered (2*n+2)).card:ℤ) := by
  let f := fun i : ℕ => 2*i+1
  have h : (positions m n good).image f = ordered (2*n+2) := by
    ext p
    constructor
    · intro hp
      obtain ⟨i,mem,rfl⟩ := mem_image.mp hp
      obtain ⟨_,t,_,a,b⟩ := mem_filter.mp mem
      have x := (good_iff _).mp a
      have y := (good_iff _).mp b
      have l := x.two_le
      have r := y.two_le
      have e : 2*n+2-f i=2*(n-i)+1 := by unfold f;omega
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by unfold f;omega,by unfold f;omega⟩,x,by rwa [e]⟩
    intro hp
    obtain ⟨u,x,y⟩ := mem_filter.mp hp
    obtain ⟨l,r⟩ := mem_Icc.mp u
    obtain ⟨i,e⟩ := x.odd_of_ne_two (by omega)
    refine mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,by omega,
      (good_iff _).mpr (by rwa [← e]),(good_iff _).mpr ?_⟩,e.symm⟩
    rwa [show 2*(n-i)+1=2*n+2-p by omega]
  rw [true_count,← h,card_image_of_injective]
  intro x y e
  unfold f at e
  omega

lemma doubled (N : ℕ) : (ordered N).card ≤ 2*(distinct N).card+1 := by
  let f := fun p : ℕ => N-p
  have inc : ordered N ⊆ insert (N/2) (distinct N ∪ (distinct N).image f) := by
    intro p hp
    obtain ⟨i,x,y⟩ := mem_filter.mp hp
    obtain ⟨l,r⟩ := mem_Icc.mp i
    rcases lt_trichotomy p (N-p) with a|a|a
    · exact mem_insert_of_mem (mem_union_left _ (mem_filter.mpr ⟨hp,a⟩))
    · exact mem_insert.mpr (.inl (by omega))
    apply mem_insert_of_mem
    apply mem_union_right
    exact mem_image.mpr ⟨N-p,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr
      ⟨by omega,by omega⟩,y,by rwa [show N-(N-p)=p by omega]⟩,by omega⟩,by unfold f;omega⟩
  have a := card_le_card inc
  have u := card_insert_le (N/2) (distinct N ∪ (distinct N).image f)
  have b := card_union_le (distinct N) ((distinct N).image f)
  have c : ((distinct N).image f).card ≤ (distinct N).card := card_image_le
  omega

theorem witness {N : ℕ} (h : 0 < (distinct N).card) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p<q ∧ p+q=N := by
  obtain ⟨p,hp⟩ := card_pos.mp h
  obtain ⟨m,t⟩ := mem_filter.mp hp
  obtain ⟨_,x,y⟩ := mem_filter.mp m
  exact ⟨p,N-p,x,y,t,by omega⟩

#print axioms false_count
#print axioms ordered_count
#print axioms doubled
#print axioms witness
end
end Coarse
