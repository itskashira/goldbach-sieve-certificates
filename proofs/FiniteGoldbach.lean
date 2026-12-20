import CTen

namespace FiniteGoldbach

/-- The range bound is part of the statement. Equal primes are allowed. -/
theorem upToTenMillion (n : ℕ) (lo : 4 ≤ n) (hi : n ≤ 10000000) (even : Even n) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q := by
  by_cases large : 8 ≤ n
  · obtain ⟨p, q, hp, hq, _, eq⟩ := Coarse.one_ten even large hi
    exact ⟨p, q, hp, hq, eq.symm⟩
  have small : n = 4 ∨ n = 6 := by
    obtain ⟨k, hk⟩ := even
    omega
  rcases small with h | h
  · subst n
    exact ⟨2, 2, by decide +kernel⟩
  · subst n
    exact ⟨3, 3, by decide +kernel⟩

#print axioms upToTenMillion
end FiniteGoldbach
