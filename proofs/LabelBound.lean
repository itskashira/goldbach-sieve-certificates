import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open Finset
noncomputable section
namespace RightLabels

variable {I K : Type*}

/-- A signed certificate can use a known capacity to cover its negative part. -/
lemma cost_one {u x y f : ℝ} (x0 : 0 ≤ x) (xu : x ≤ u) (y0 : 0 ≤ y)
    (anchor : 0 < y → f = 1 ∧ y ≤ 1) :
    u*y ≤ x*y + (u-x)*f + u*max (-f) 0 := by
  have u0 : 0 ≤ u := x0.trans xu
  by_cases h : 0 < y
  · obtain ⟨rfl,h1⟩ := anchor h
    have a := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr xu)
    have b := mul_nonneg u0 (le_max_right (-1:ℝ) 0)
    linarith
  · have hy : y = 0 := le_antisymm (le_of_not_gt h) y0
    rw [hy, mul_zero, mul_zero, zero_add]
    by_cases pos : 0 ≤ f
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr xu) pos)
        (mul_nonneg u0 (le_max_right _ _))
    · rw [max_eq_left (by linarith : 0 ≤ -f)]
      have t := mul_nonneg x0 (by linarith : 0 ≤ -f)
      linarith

def weight (T : Finset K) (c : K → ℝ) (v : K → I → ℝ) (i : I) :=
  ∑ k ∈ T, c k * v k i

lemma weighted (S : Finset I) (T : Finset K) (c : K → ℝ) (v : K → I → ℝ)
    (b : I → ℝ) :
    (∑ i ∈ S, b i * weight T c v i) =
      ∑ k ∈ T, c k * ∑ i ∈ S, b i * v k i := by
  simp only [weight, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => by ring

/-- No bound on the coefficients, no assumption on unobserved patterns.
    A, u and v are supplied. Of the hidden true labels, only moments of b
    occur on the right of the inequality. -/
theorem signed_cost (S : Finset I) (T : Finset K) (c : K → ℝ) (v : K → I → ℝ)
    (u x y b : I → ℝ)
    (x0 : ∀ i ∈ S, 0 ≤ x i) (xu : ∀ i ∈ S, x i ≤ u i)
    (y0 : ∀ i ∈ S, 0 ≤ y i)
    (anchor : ∀ i ∈ S, 0 < y i → weight T c v i = 1 ∧ y i ≤ 1)
    (moments : ∀ k ∈ T, (∑ i ∈ S, (u i-x i)*v k i) = ∑ i ∈ S, b i*v k i) :
    (∑ i ∈ S, u i*y i) ≤
      (∑ i ∈ S, x i*y i) + (∑ k ∈ T, c k * ∑ i ∈ S, b i*v k i) +
      ∑ i ∈ S, u i * max (-weight T c v i) 0 := by
  have e : (∑ i ∈ S, (u i-x i)*weight T c v i) =
      ∑ k ∈ T, c k * ∑ i ∈ S, b i*v k i := by
    rw [weighted S T c v (fun i => u i - x i)]
    exact sum_congr rfl fun k h => by rw [moments k h]
  rw [← e, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_le_sum fun i h => cost_one (x0 i h) (xu i h) (y0 i h) (anchor i h)

/-- A simple pair of pointwise bounds yields a witness, independently of
    which true positions were used to tabulate the observations. -/
theorem forced {S : Finset I} {u y x : I → ℝ} {Q : ℝ}
    (cert : (∑ i ∈ S, u i*y i) ≤ (∑ i ∈ S, x i*y i) + Q)
    (strict : Q < ∑ i ∈ S, u i*y i) :
    ∃ i ∈ S, 0 < x i*y i := by
  by_contra h
  have t : (∑ i ∈ S, x i*y i) ≤ 0 := sum_nonpos fun i hi =>
    le_of_not_gt fun hp => h ⟨i,hi,hp⟩
  linarith

#print axioms cost_one
#print axioms weighted
#print axioms signed_cost
#print axioms forced
end RightLabels
