import BitCore
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace Coarse
open Finset BitCenter

def value (d n : ℕ) (f : ℕ → ℤ) : ℤ :=
  ∑ i ∈ range n, f i * ((2:ℤ)^d)^i

def fits (d n : ℕ) (f : ℕ → ℤ) : Prop := ∀ i < n, 0 ≤ f i ∧ f i < (2:ℤ)^d

lemma value_succ (d n : ℕ) (f : ℕ → ℤ) :
    value d (n+1) f = (2:ℤ)^d * value d n (fun i => f (i+1)) + f 0 := by
  unfold value
  rw [sum_range_succ',mul_sum]
  simp only [pow_zero,mul_one]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [pow_succ]
  ring

lemma tail {d n : ℕ} {f : ℕ → ℤ} (h : fits d (n+1) f) :
    fits d n (fun i => f (i+1)) := fun i hi => h (i+1) (by omega)

lemma value_range {d n : ℕ} {f : ℕ → ℤ} (h : fits d n f) :
    0 ≤ value d n f ∧ value d n f < (2:ℤ)^(d*n) := by
  induction n generalizing f with
  | zero => simp [value]
  | succ n ih =>
    have a := ih (tail h)
    have b := h 0 (by omega)
    rw [value_succ,Nat.mul_succ,pow_add]
    constructor
    · exact add_nonneg (mul_nonneg (by positivity) a.1) b.1
    have u := mul_le_mul_of_nonneg_left (show value d n (fun i => f (i+1))+1 ≤
        (2:ℤ)^(d*n) by omega) (show 0 ≤ (2:ℤ)^d by positivity)
    linarith only [u,b.2]

lemma read_in {d n : ℕ} {f : ℕ → ℤ} (h : fits d n f)
    {i r : ℕ} (hi : i < n) (hr : r < d) :
    (value d n f).toNat.testBit (d*i+r) = (f i).toNat.testBit r := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    have a := (value_range (tail h)).1
    have b := h 0 (by omega)
    have b' : (f 0).toNat < 2^d := by
      have e : f 0 < (↑(2^d:ℕ) : ℤ) := by simpa using b.2
      omega
    have step : (value d (n+1) f).toNat =
        2^d * (value d n (fun j => f (j+1))).toNat + (f 0).toNat := by
      rw [value_succ,Int.toNat_add (by exact mul_nonneg (by positivity) a) b.1,
        Int.toNat_mul (by positivity) a,Int.toNat_pow_of_nonneg (by decide)]
      rfl
    rw [step,Nat.testBit_two_pow_mul_add _ b']
    cases i with
    | zero => simp [hr]
    | succ i =>
      rw [Nat.mul_succ,ite_eq_right (by omega),show d*i+d+r-d=d*i+r by omega]
      exact ih (tail h) (by omega)

lemma read_bits {d n : ℕ} {f : ℕ → ℤ} (h : fits d n f)
    (i : ℕ) {r : ℕ} (hr : r < d) :
    (value d n f).toNat.testBit (d*i+r) = true ↔ i<n ∧ (f i).toNat.testBit r = true := by
  by_cases hi : i < n
  · rw [read_in h hi hr]; simp [hi]
  have a := value_range h
  have u : (value d n f).toNat < 2^(d*n) := by
    have b : value d n f < (↑(2^(d*n):ℕ) : ℤ) := by simpa using a.2
    omega
  have s : d*n ≤ d*i+r := (Nat.mul_le_mul_left d (le_of_not_gt hi)).trans (by omega)
  rw [Nat.testBit_lt_two_pow (u.trans_le (Nat.pow_le_pow_right (by decide) s))]
  simp [hi]

lemma geom_val {d : ℕ} (hd : 0 < d) (n c : ℕ) :
    ((geom d n * c : ℕ) : ℤ) = value d n (fun _ => c) := by
  induction n with
  | zero => simp [geom,value]
  | succ n ih =>
    rw [(geo_step hd n (geo_prod hd n)).1,value_succ,← ih]
    push_cast
    ring

theorem read_geom {d : ℕ} (hd : 0 < d) (n c : ℕ) (hc : c < 2^d)
    (i : ℕ) {r : ℕ} (hr : r < d) :
    (geom d n * c).testBit (d*i+r) = true ↔ i<n ∧ c.testBit r = true := by
  have h : fits d n (fun _ => c) := by
    intro _ _
    dsimp only
    exact ⟨by omega,by exact_mod_cast hc⟩
  have t := read_bits h i hr
  rw [← geom_val hd n c] at t
  simpa only [Int.toNat_natCast] using t

#print axioms read_bits
#print axioms read_geom
end Coarse
