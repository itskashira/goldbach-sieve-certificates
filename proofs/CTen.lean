import CNumeric
import CCount

namespace Coarse
open Finset

lemma stable {m n : ℕ} (h : n<m) (u v : ℕ → ℤ) :
    conv (n+1) n u v = conv m n u v := by
  unfold conv
  calc
    _ = ∑ i ∈ range (n+1), ∑ j ∈ range m, if i+j=n then u i*v j else 0 := by
      refine sum_congr rfl fun i _ => ?_
      rw [single_conv,single_conv]
      by_cases a : i≤n
      · rw [ite_eq_left (by omega),ite_eq_left (by omega)]
      rw [ite_eq_right (by omega),ite_eq_right (by omega)]
    _ = _ := sum_subset (range_mono h) (by
      intro i _ no
      have ne : ¬i<n+1 := fun a => no (mem_range.mpr a)
      rw [single_conv,ite_eq_right (by omega)])

noncomputable def margin (N z : ℕ) := score (N/2) (N/2-1) z

lemma to_score {N m n : ℕ} (e : N=2*n+2) (hi : n<m) (z : ℕ) :
    margin N z = score m n z := by
  rw [margin,show N/2-1=n by omega,show N/2=n+1 by omega]
  exact stable hi _ _

lemma margin_le {N : ℕ} (ev : Even N) (lo : 6 ≤ N) (z : ℕ) :
    margin N z ≤ ((ordered N).card:ℤ) := by
  obtain ⟨a,e⟩ := ev
  refine (score_le _ _ _).trans ?_
  rw [ordered_count (by omega),show 2*(N/2-1)+2=N by omega]

theorem fixed {N : ℕ} (ev : Even N) (lo : 6 ≤ N) (hi : N ≤ 10000000) :
    floorAt (N/2-1) ≤ margin N 61 := by
  obtain ⟨a,e⟩ := ev
  rw [to_score (n:=N/2-1) (m:=5000000) (by omega) (by omega)]
  exact from_pass (z:=61) check61.1 (by omega) (by omega)

theorem boundary :
    margin 9997544 61 = 1582 ∧ margin 9997544 60 = -2296 := by
  have a := digit_at 61 (i:=4998771) (by decide)
  have b := digit_at 60 (i:=4998771) (by decide)
  rw [check61.2,lane,show floorAt 4998771=1582 by decide] at a
  rw [check60,lane,show floorAt 4998771=1582 by decide] at b
  rw [to_score (n:=4998771) (m:=5000000) (by decide) (by decide) 61,
      to_score (n:=4998771) (m:=5000000) (by decide) (by decide) 60]
  omega

theorem sharp {N : ℕ} (ev : Even N) (lo : 6 ≤ N) (hi : N ≤ 10000000) :
    1582*(N:ℤ) ≤ 9997544*margin N 61 ∧
      (1582*(N:ℤ) = 9997544*margin N 61 ↔ N = 9997544) := by
  have t := fixed ev lo hi
  obtain ⟨a,e⟩ := ev
  by_cases eq : N=9997544
  · rw [eq,boundary.1]; decide
  unfold floorAt at t
  split_ifs at t <;> omega

theorem minimum :
    IsLeast {z : ℕ | ∀ N : ℕ, Even N → 6 ≤ N → N ≤ 10000000 → 0 < margin N z} 61 := by
  constructor
  · intro N ev lo hi
    have a := (sharp ev lo hi).1
    omega
  intro z h
  have a := h 9997544 (by decide) (by decide) (by decide)
  by_contra bad
  have b : margin 9997544 z ≤ margin 9997544 60 := increasing _ _ (by omega)
  rw [boundary.2] at b
  omega

theorem ordered_ten {N : ℕ} (ev : Even N) (lo : 6 ≤ N) (hi : N ≤ 10000000) :
    1582*N ≤ 9997544*(ordered N).card := by
  have a := (sharp ev lo hi).1
  have b := margin_le ev lo 61
  omega

theorem distinct_ten {N : ℕ} (ev : Even N) (lo : 1000000 ≤ N) (hi : N ≤ 10000000) :
    791 ≤ (distinct N).card := by
  have t := fixed ev (by omega) hi
  have a := margin_le ev (by omega) 61
  have b := doubled N
  unfold floorAt at t
  split_ifs at t <;> omega

theorem one_ten {N : ℕ} (ev : Even N) (lo : 8 ≤ N) (hi : N ≤ 10000000) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p<q ∧ p+q=N := by
  have t := fixed ev (by omega) hi
  have a := margin_le ev (by omega) 61
  have b := doubled N
  apply witness
  unfold floorAt at t
  split_ifs at t <;> omega

#print axioms fixed
#print axioms boundary
#print axioms sharp
#print axioms minimum
#print axioms ordered_ten
#print axioms distinct_ten
#print axioms one_ten
end Coarse
