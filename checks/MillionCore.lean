import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases

open Finset
namespace Million
-- The larger factor test costs 2 when v divides b!, and 1 for a partial gcd.
-- It can differ from the divisor count on squares. Only zero detection is needed.
def mark (b v : ℕ) : ℕ :=
  let g := Nat.gcd v (Nat.factorial b)
  if g = 1 then 0 else if g = v then 2 else 1

def hits (N a b x : ℕ) := mark a x + mark b (N-x)

lemma mark_le (b v : ℕ) : mark b v ≤ 2 := by
  unfold mark
  dsimp only
  split
  · decide
  · split <;> decide

lemma prime_of_zero (b v : ℕ) (hv : 1 < v) (hvb : v < (b+1)^2)
    (h : mark b v = 0) : Nat.Prime v := by
  have eq : Nat.gcd v (Nat.factorial b) = 1 := by
    by_contra hn
    simp only [mark,hn,↓reduceIte] at h
    split at h <;> omega
  by_contra bad
  have p := Nat.minFac_prime (show v ≠ 1 by omega)
  have le : Nat.minFac v ≤ b := by
    by_contra h
    have t := Nat.pow_le_pow_left (show b+1 ≤ Nat.minFac v by omega) 2
    exact hvb.not_ge (t.trans (Nat.minFac_sq_le_self (by omega) bad))
  have dv := Nat.dvd_gcd (Nat.minFac_dvd v) (Nat.dvd_factorial p.pos le)
  rw [eq] at dv
  exact p.not_dvd_one dv

def pairs (N lo : ℕ) := (Finset.Icc lo (N/2)).filter fun x => Nat.Prime x ∧ Nat.Prime (N-x)

def ledger (N a b lo : ℕ) : List ℕ → ℕ × ℕ
  | [] => (0,0)
  | x::xs =>
    if lo ≤ x ∧ x ≤ N/2 ∧ 1 < x ∧ 1 < N-x ∧ x < (a+1)^2 ∧ N-x < (b+1)^2 then
      let y := ledger N a b (x+1) xs
      let k := hits N a b x
      (y.1 + (1 + k.choose 2), y.2 + (k + k.choose 3))
    else (0,0)

lemma algebra (k : ℕ) (h : k ≤ 4) :
    1 + k.choose 2 ≤ (k + k.choose 3) + (if k = 0 then 1 else 0) := by
  interval_cases k <;> decide

theorem correct (N a b lo : ℕ) (xs : List ℕ) :
    (ledger N a b lo xs).1 ≤ (ledger N a b lo xs).2 + (pairs N lo).card := by
  induction xs generalizing lo with
  | nil => simp [ledger]
  | cons x xs ih =>
    rw [ledger]
    split
    case isFalse => simp
    case isTrue h =>
      obtain ⟨l,u,x1,y1,x2,y2⟩ := h
      have sub : pairs N (x+1) ⊆ pairs N lo := by
        intro a ha
        obtain ⟨e,pr⟩ := mem_filter.mp ha
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by have := (mem_Icc.mp e).1; omega,
          (mem_Icc.mp e).2⟩,pr⟩
      have hc : (pairs N (x+1)).card + (if hits N a b x = 0 then 1 else 0) ≤
          (pairs N lo).card := by
        split
        case isTrue e =>
          have ha := Nat.add_eq_zero_iff.mp e
          have xp : x ∈ pairs N lo := mem_filter.mpr ⟨mem_Icc.mpr ⟨l,u⟩,
            prime_of_zero a x x1 x2 ha.1, prime_of_zero b (N-x) y1 y2 ha.2⟩
          have ne : x ∉ pairs N (x+1) := by
            intro w
            have := (mem_Icc.mp (mem_filter.mp w).1).1
            omega
          rw [← card_insert_of_notMem ne]
          exact card_le_card (insert_subset xp sub)
        case isFalse => simpa using card_le_card sub
      have hr := algebra (hits N a b x) (Nat.add_le_add (mark_le a x) (mark_le b (N-x)))
      have tail := ih (x+1)
      dsimp only
      omega

theorem certified (N a b lo r : ℕ) (xs : List ℕ)
    (ok : (ledger N a b lo xs).2 + r ≤ (ledger N a b lo xs).1) :
    r ≤ (pairs N lo).card := by
  have h := correct N a b lo xs
  omega
end Million
#print axioms Million.correct
#print axioms Million.certified
