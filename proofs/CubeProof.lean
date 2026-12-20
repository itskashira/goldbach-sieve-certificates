import CubeCover
import CubeBound

namespace Coarse.Cube

theorem rate_all {N z : ℕ} (ev : Even N) (lo : 8≤N) (hi : N≤10000000)
    (wide : N<(z+1)^3) (ne : N≠992) :
    (N:ℝ) < (margin N z:ℝ)*(Real.log N)^2 :=
  log_bound ev lo wide (entire (by omega) (by omega)) ne

theorem lower_all {N z : ℕ} (ev : Even N) (lo : 8≤N) (hi : N≤10000000)
    (wide : N<(z+1)^3) :
    2 ≤ margin N z ∧ (1000000≤N → 5548≤margin N z) := by
  obtain ⟨n,e⟩ := ev
  obtain ⟨c,k,⟨a,_,b,_⟩,d⟩ := entire (n:=N/2-1) (by omega) (by omega) z (by omega)
  rw [show 2*(N/2-1)+2=N by omega] at d
  exact ⟨le_trans (by exact_mod_cast a) d,fun h => le_trans (by exact_mod_cast b (by omega)) d⟩

theorem below : margin 992 9 = 20 ∧ (margin 992 9:ℝ)*(Real.log 992)^2 < 992 := by
  have t := digit_at (m:=496) (z:=9) (b:=31) (i:=495) (by decide) (by decide) (by decide)
  rw [edge992] at t
  change (8388628:ℤ)=8388608+margin 992 9 at t
  have e : margin 992 9 = 20 := by omega
  exact ⟨e,below992 _ e⟩

theorem minimum : margin 1002172 100 = 5548 ∧ 100^3 ≤ (1002172:ℕ) ∧ (1002172:ℕ)<101^3 := by
  have t := digit_at (m:=501086) (z:=100) (b:=1001) (i:=501085) (by decide) (by decide) (by decide)
  rw [edgeMin] at t
  change (8394156:ℤ)=8388608+margin 1002172 100 at t
  exact ⟨by omega,by decide⟩

theorem representations {N : ℕ} (ev : Even N) (lo : 1000000≤N) (hi : N≤10000000) :
    2774 ≤ (distinct N).card := by
  have h := (lower_all (z:=215) ev (by omega) hi (by norm_num;omega)).2 lo
  have t := margin_le ev (by omega) 215
  have a := doubled N
  omega

theorem lower_ordered {N : ℕ} (ev : Even N) (lo : 8≤N) (hi : N≤10000000)
    (ne : N≠992) : (N:ℝ)<((ordered N).card:ℝ)*(Real.log N)^2 := by
  have v := rate_all (z:=215) ev lo hi (by norm_num;omega) ne
  have t := margin_le ev (by omega) 215
  exact v.trans_le (mul_le_mul_of_nonneg_right (by exact_mod_cast t) (sq_nonneg _))

#print axioms rate_all
#print axioms lower_all
#print axioms below
#print axioms minimum
#print axioms representations
#print axioms lower_ordered
end Coarse.Cube
