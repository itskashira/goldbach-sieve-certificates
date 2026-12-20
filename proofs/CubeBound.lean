import CubeLogic
import Mathlib.Analysis.Complex.ExponentialBounds

namespace Coarse.Cube
open Real

theorem log_test {N k c : ℕ} (low : 1<N) (ok : 2^k ≤ N^128)
    (ineq : N*1280000^2 < c*(6931*k)^2) :
    (N:ℝ) < (c:ℝ)*(Real.log N)^2 := by
  have p : 0<(N:ℝ) := Nat.cast_pos.mpr (by omega)
  have a : (2:ℝ)^k ≤ (N:ℝ)^128 := by exact_mod_cast ok
  have b := Real.log_le_log (by positivity) a
  rw [Real.log_pow,Real.log_pow] at b
  have h := mul_le_mul_of_nonneg_left
    (show (6931:ℝ)/10000 ≤ Real.log 2 by linarith [Real.log_two_gt_d9])
    (Nat.cast_nonneg (α:=ℝ) k)
  have l : 6931*(k:ℝ) ≤ 1280000*Real.log N := by
    norm_num at b
    linarith
  have d : (N:ℝ)*1280000^2 < (c:ℝ)*(6931*(k:ℝ))^2 := by exact_mod_cast ineq
  have m := d.trans_le (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) l 2) (Nat.cast_nonneg c))
  linarith

theorem below992 (z : ℤ) (h : z=20) : (z:ℝ)*(Real.log 992)^2 < 992 := by
  have a := Real.log_le_log (by norm_num : (0:ℝ)<992)
    (by norm_num : (992:ℝ) ≤ 2^10)
  rw [Real.log_pow] at a
  have b : Real.log 992 < 7 := by norm_num at a; linarith [Real.log_two_lt_d9]
  have e := pow_lt_pow_left₀ b (Real.log_nonneg (by norm_num : (1:ℝ)≤992)) (by decide : 2≠0)
  rw [h]
  norm_num
  linarith

theorem log_bound {N z : ℕ} (ev : Even N) (lo : 8≤N) (cap : N < (z+1)^3)
    (hyp : guarantee (N/2-1)) (good : N≠992) :
    (N:ℝ)<(margin N z:ℝ)*(Real.log N)^2 := by
  obtain ⟨n,e⟩ := ev
  have eq : 2*(N/2-1)+2=N := by omega
  obtain ⟨c,k,⟨_,_,_,a,b⟩,d⟩ := hyp z (by omega)
  rw [eq] at a b d
  have t : (c:ℝ)≤(margin N z:ℝ) := by exact_mod_cast d
  exact (log_test (by omega) a (b (by omega))).trans_le
    (mul_le_mul_of_nonneg_right t (sq_nonneg _))

#print axioms log_test
#print axioms below992
#print axioms log_bound
end Coarse.Cube
