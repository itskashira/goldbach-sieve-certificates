import BitCore

namespace Coarse
open BitCenter

def admissible (b i : ℕ) : Prop :=
  1 ≤ i ∧ ∀ d : ℕ, 2 ≤ d → d ≤ b → d ∣ 2*i+1 → d = 2*i+1

def line (m j : ℕ) : ℕ :=
  if 2*j+3 ≤ 56 ∨ Nat.gcd (2*j+3) (Nat.factorial 56) = 1 then
    geom (2*j+3) (m/(2*j+3)+1) <<< (3*j+4) else 0

def tab (m b : ℕ) :=
  let z := interval 1 (m-1)
  z &&& (z ^^^ union (line m) ((b-1)/2))

lemma div_odd (i j : ℕ) :
    (3*j+4 ≤ i ∧ 2*j+3 ∣ i-(3*j+4)) ↔
      2*j+3 < 2*i+1 ∧ 2*j+3 ∣ 2*i+1 := by
  constructor
  · rintro ⟨l,k,e⟩
    refine ⟨by omega,2*k+3,?_⟩
    have h : (2*j+3)*(2*k+3)=2*((2*j+3)*k)+3*(2*j+3) := by ring
    omega
  rintro ⟨l,k,e⟩
  have odd : ¬2 ∣ k := by
    intro a
    have t : 2 ∣ 2*i+1 := by rw [e]; exact dvd_mul_of_dvd_right a (2*j+3)
    omega
  have bound : 2*j+3 < (2*j+3)*k := by omega
  have k3 : 3 ≤ k := by
    have := (Nat.mul_lt_mul_left (show 0 < 2*j+3 by omega)).mp
      (show (2*j+3)*1 < (2*j+3)*k by simpa using bound)
    omega
  have h2 : k = 2*((k-3)/2)+3 := by omega
  have h : (2*j+3)*k = 2*((2*j+3)*((k-3)/2))+3*(2*j+3) := by
    conv => lhs; rw [h2]
    ring
  exact ⟨by omega,(k-3)/2,by omega⟩

lemma bit_line {m i : ℕ} (hi : i < m) (j : ℕ) :
    (line m j).testBit i = true ↔
      (2*j+3 ≤ 56 ∨ Nat.gcd (2*j+3) (Nat.factorial 56) = 1) ∧
        2*j+3 < 2*i+1 ∧ 2*j+3 ∣ 2*i+1 := by
  unfold line
  split
  next h =>
    have t := Nat.lt_mul_div_succ m (by omega : 0 < 2*j+3)
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true,decide_eq_true_eq,
      bit_geom (by omega) _ _ (by omega),div_odd]
    simp only [h,true_and]
  next h => rw [iff_false_intro h]; simp

lemma prime_admit {i : ℕ} (hp : Nat.Prime (2*i+1)) (b : ℕ) : admissible b i := by
  refine ⟨by have := hp.two_le; omega,?_⟩
  intro d l _ dv
  exact (Nat.dvd_prime hp).mp dv |>.resolve_left (by omega)

lemma admit_lower {a b i : ℕ} (l : a ≤ b) (h : admissible b i) : admissible a i :=
  ⟨h.1,fun d t k => h.2 d t (k.trans l)⟩

theorem bit_tab (m b i : ℕ) :
    (tab m b).testBit i = true ↔ i<m ∧ admissible b i := by
  have diff (z y : ℕ) : (z &&& (z ^^^ y)).testBit i = true ↔
      z.testBit i = true ∧ ¬ y.testBit i = true := by
    rw [Nat.testBit_and,Nat.testBit_xor]
    cases z.testBit i <;> cases y.testBit i <;> decide
  unfold tab
  simp only [diff,bit_interval,bit_union]
  constructor
  · rintro ⟨⟨lo,hi⟩,no⟩
    have u : i < m := by omega
    refine ⟨u,lo,?_⟩
    intro d dl db dv
    have dt := Nat.le_of_dvd (by omega : 0 < 2*i+1) dv
    by_contra ne
    have prime := Nat.minFac_prime (show d ≠ 1 by omega)
    have pd := Nat.minFac_dvd d
    have pt := Nat.le_of_dvd (show 0 < d by omega) pd
    have pit := pd.trans dv
    have p2 : d.minFac ≠ 2 := by intro e; rw [e] at pit; omega
    obtain ⟨t,e⟩ := prime.odd_of_ne_two p2
    have l := prime.two_le
    have a : d.minFac=2*(t-1)+3 := by omega
    have allow : d.minFac ≤ 56 ∨ d.minFac.gcd (Nat.factorial 56) = 1 := by
      by_cases h : d.minFac ≤ 56
      · exact .inl h
      exact .inr (prime.coprime_iff_not_dvd.mpr (fun w => h (prime.dvd_factorial.mp w)))
    apply no
    refine ⟨t-1,by omega,(bit_line u (t-1)).mpr ?_⟩
    rw [← a]
    exact ⟨allow,by omega,pit⟩
  rintro ⟨hi,lo,h⟩
  refine ⟨⟨lo,by omega⟩,?_⟩
  rintro ⟨j,l,t⟩
  obtain ⟨_,lt,dv⟩ := (bit_line hi j).mp t
  exact lt.ne (h _ (by omega) (by omega) dv)

theorem full_tab {m b : ℕ} (cap : 2*m ≤ (b+1)^2) (i : ℕ) :
    (tab m b).testBit i = true ↔ i<m ∧ Nat.Prime (2*i+1) := by
  rw [bit_tab]
  constructor
  · rintro ⟨hi,lo,h⟩
    refine ⟨hi,?_⟩
    by_contra bad
    have prime := Nat.minFac_prime (by omega : 2*i+1 ≠ 1)
    have sq := Nat.minFac_sq_le_self (by omega : 0 < 2*i+1) bad
    have l : (2*i+1).minFac ≤ b := by
      by_contra b'
      have s := Nat.pow_le_pow_left (by omega : b+1 ≤ (2*i+1).minFac) 2
      omega
    have e := h _ prime.two_le l (Nat.minFac_dvd _)
    rw [e] at prime
    exact bad prime
  exact fun h => ⟨h.1,prime_admit h.2 b⟩

#print axioms bit_tab
#print axioms full_tab
end Coarse
