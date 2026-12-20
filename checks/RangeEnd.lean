-- Concatenated after the individual blocks by make_range.py.
namespace PairRange

set_option maxHeartbeats 4000000
set_option maxRecDepth 65536

theorem small (n : ℕ) (lower : 4 ≤ n) (upper : n < 100)
    (even : n % 2 = 0) (a : n ≠ 16) (b : n ≠ 44) : Gol n := by
  have h : ∀ m ∈ Finset.Ico 4 100, m%2 = 0 → m ≠ 16 → m ≠ 44 →
      ∃ x ∈ Finset.Icc 2 50, m/3 < x ∧ x ≤ m/2 ∧
        Nat.Prime x ∧ Nat.Prime (m-x) := by
    decide +kernel
  obtain ⟨x,_,lo,hi,p,q⟩ := h n (Finset.mem_Ico.mpr ⟨lower,upper⟩) even a b
  exact ⟨x,lo,hi,by omega,p,q⟩

theorem no16 : ¬∃ x : ℕ, 16/3 < x ∧ x ≤ 16/2 ∧ Nat.Prime x ∧ Nat.Prime (16-x) := by
  have h : ∀ x ∈ Finset.Icc 6 8, ¬(Nat.Prime x ∧ Nat.Prime (16-x)) := by decide +kernel
  rintro ⟨x,lo,hi,hp⟩
  exact h x (Finset.mem_Icc.mpr ⟨lo,hi⟩) hp

theorem no44 : ¬∃ x : ℕ, 44/3 < x ∧ x ≤ 44/2 ∧ Nat.Prime x ∧ Nat.Prime (44-x) := by
  have h : ∀ x ∈ Finset.Icc 15 22, ¬(Nat.Prime x ∧ Nat.Prime (44-x)) := by decide +kernel
  rintro ⟨x,lo,hi,hp⟩
  exact h x (Finset.mem_Icc.mpr ⟨lo,hi⟩) hp

theorem central (n : ℕ) (lower : 4 ≤ n) (upper : n ≤ 1000000) (even : n%2 = 0) :
    (∃ x : ℕ, n/3 < x ∧ x ≤ n/2 ∧ x ≤ n/3+1260 ∧
      Nat.Prime x ∧ Nat.Prime (n-x)) ↔ n ≠ 16 ∧ n ≠ 44 := by
  constructor
  · rintro ⟨x,l,h,_,p,q⟩
    exact ⟨fun e => no16 (e ▸ (show ∃ x : ℕ, n/3 < x ∧ x ≤ n/2 ∧ Nat.Prime x ∧ Nat.Prime (n-x)
      from ⟨x,l,h,p,q⟩)),fun e => no44 (e ▸ (show ∃ x : ℕ, n/3 < x ∧ x ≤ n/2 ∧ Nat.Prime x ∧ Nat.Prime (n-x)
      from ⟨x,l,h,p,q⟩))⟩
  · rintro ⟨a,b⟩
    by_cases k : n<100
    · exact small n lower k even a b
    · exact interval n (by omega) upper even

theorem ordinary (n : ℕ) (lower : 4 ≤ n) (upper : n ≤ 1000000) (even : n%2 = 0) :
    ∃ x y : ℕ, Nat.Prime x ∧ Nat.Prime y ∧ x+y=n := by
  by_cases a : n = 16
  · subst n; exact ⟨5,11,by decide +kernel⟩
  by_cases b : n = 44
  · subst n; exact ⟨13,31,by decide +kernel⟩
  obtain ⟨x,_,hi,_,p,q⟩ := (central n lower upper even).mpr ⟨a,b⟩
  exact ⟨x,n-x,p,q,by omega⟩

theorem tight (x : ℕ) (lo : 896128/3 < x) (px : Nat.Prime x) (py : Nat.Prime (896128-x)) :
    896128/3+1260 ≤ x := by
  by_contra! bad
  have invalid : ∀ y ∈ Finset.Icc 298710 299968,
      Nat.gcd (y*(896128-y)) (Nat.factorial 816) ≠ 1 := by decide +kernel
  apply invalid x (Finset.mem_Icc.mpr (by omega))
  change Nat.Coprime (x*(896128-x)) (Nat.factorial 816)
  exact Nat.coprime_mul_iff_left.mpr ⟨px.coprime_factorial_of_lt (by omega),
    py.coprime_factorial_of_lt (by omega)⟩

theorem witness : Nat.Prime 299969 ∧ Nat.Prime 596159 ∧ 299969+596159=896128 := by
  refine ⟨?_,?_,rfl⟩
  · apply Million.prime_of_zero 816
    all_goals decide +kernel
  · apply Million.prime_of_zero 816
    all_goals decide +kernel

theorem optimal (c : ℕ) :
    (∀ n : ℕ, 4 ≤ n → n ≤ 1000000 → n%2=0 → n≠16 → n≠44 →
      ∃ x : ℕ, n/3 < x ∧ x ≤ n/2 ∧ x ≤ n/3+c ∧ Nat.Prime x ∧ Nat.Prime (n-x)) ↔
    1260 ≤ c := by
  constructor
  · intro h
    obtain ⟨x,lo,_,hx,px,py⟩ := h 896128 (by decide) (by decide) rfl (by decide) (by decide)
    have ht := tight x lo px py
    omega
  · intro h n lo hi even a b
    obtain ⟨x,u,v,w,p,q⟩ := (central n lo hi even).mpr ⟨a,b⟩
    exact ⟨x,u,v,by omega,p,q⟩
end PairRange
#print axioms PairRange.central
#print axioms PairRange.ordinary
#print axioms PairRange.tight
#print axioms PairRange.witness
#print axioms PairRange.optimal
