import Mathlib.Tactic

/-! Polynomial parameter obstruction. The coefficient identity is formalised
over Q in one variable. The integral specialisation and analytic character
estimates are not used here. -/
open Polynomial Finset
namespace PolynomialSign
variable {ι : Type*}

lemma reflection_lc (p : ℚ[X]) (n : ℚ) (hp : 0 < p.natDegree) :
    (C n - p).leadingCoeff = -p.leadingCoeff := by
  rw [sub_eq_add_neg, leadingCoeff_add_of_degree_lt, leadingCoeff_neg]
  exact degree_lt_degree (by simpa using hp)

lemma leading_prod (s : Finset ι) (p : ι → ℚ[X]) :
    (∏ i ∈ s, p i).leadingCoeff = ∏ i ∈ s, (p i).leadingCoeff := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, leadingCoeff_mul, ih, prod_insert ha]

theorem obstruction (s : Finset ι) (p : ι → ℚ[X]) (n c : ℚ) (A B : ℚ[X])
    (hp : ∀ i ∈ s, 0 < (p i).natDegree)
    (h : B^2 * (∏ i ∈ s, p i * (C n - p i)) = C c * A^2) :
    c * A.leadingCoeff^2 =
      (-1:ℚ)^s.card * (B.leadingCoeff * ∏ i ∈ s,(p i).leadingCoeff)^2 := by
  have he := congrArg Polynomial.leadingCoeff h.symm
  rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_pow, leadingCoeff_mul,
      leadingCoeff_pow, leading_prod] at he
  have h1 : ∀ i ∈ s, (p i * (C n - p i)).leadingCoeff =
      (-1:ℚ) * (p i).leadingCoeff^2 := by
    intro i hi
    rw [leadingCoeff_mul, reflection_lc (p i) n (hp i hi)]
    ring
  rw [prod_congr rfl h1, prod_mul_distrib, prod_const, prod_pow] at he
  rw [he]
  ring

theorem no_odd (k : ℕ) (c a b : ℚ) (hk : Odd k) (hc : 0 < c) (ha : a ≠ 0)
    (hh : c * a^2 = (-1:ℚ)^k * b^2) : False := by
  rw [hk.neg_one_pow] at hh
  have hpos : 0 < c * a^2 := by positivity
  nlinarith [sq_nonneg b]

theorem private_prime (n m p : ℕ) (hnm : n < m)
    (hp : m - n < p) (hpn : p ∣ n) (hpm : p ∣ m) : False := by
  have hx := Nat.le_of_dvd (Nat.sub_pos_of_lt hnm) (Nat.dvd_sub hpm hpn)
  omega

#print axioms obstruction
#print axioms no_odd
#print axioms private_prime
end PolynomialSign
