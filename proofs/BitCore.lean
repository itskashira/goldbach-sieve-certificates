import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.Ring

namespace BitCenter

def interval (a b : Nat) : Nat := ((1 <<< (b+1-a)) - 1) <<< a
def geom (d t : Nat) : Nat := ((1 <<< (d*t)) - 1) / ((1 <<< d) - 1)
def offset (A d : Nat) : Nat := if A=0 then 2*d else d-1-((A-1)%d)
def strike (A M d : Nat) : Nat := geom d (M/d+1) <<< offset A d
def union (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => union f k ||| f k
def table (A M b : Nat) : Nat :=
  let z := interval (2-A) M
  z &&& (z ^^^ union (fun k => strike A M (k+2)) (b-1))
def pair (z h : Nat) : Nat := (z <<< h) &&& (z >>> h)
def cover (z a b : Nat) : Nat := union (fun k => pair z (k+a)) (b+1-a)

lemma bit_interval (a b n : ℕ) :
    (interval a b).testBit n = true ↔ a ≤ n ∧ n ≤ b := by
  rw [interval, Nat.testBit_shiftLeft, Nat.shiftLeft_eq,one_mul, Nat.testBit_two_pow_sub_one]
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  omega

lemma geo_step {d : ℕ} (hd : 0 < d) (t : ℕ) (e : (2^d-1)*geom d t+1=2^(d*t)) :
    geom d (t+1) = 2^d * geom d t + 1 ∧ (2^d-1)*geom d (t+1)+1=2^(d*(t+1)) := by
  have high := Nat.one_lt_two_pow hd.ne'
  have r : (2^d-1)*(2^d * geom d t + 1)+1=2^(d*(t+1)) := by
    calc
      _ = ((2^d-1)*geom d t)*2^d+(2^d-1+1) := by ring
      _ = ((2^d-1)*geom d t+1)*2^d := by rw [Nat.sub_add_cancel high.le]; ring
      _ = _ := by rw [e,Nat.mul_succ,pow_add]
  have eq : geom d (t+1) = 2^d * geom d t + 1 := by
    simp only [geom,Nat.shiftLeft_eq,one_mul] at r ⊢
    rw [← r, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (show 0 < 2^d-1 by omega)]
  exact ⟨eq,by rw [eq];exact r⟩

lemma geo_prod {d : ℕ} (hd : 0 < d) (t : ℕ) :
    (2^d-1)*geom d t+1=2^(d*t) := by
  induction t with
  | zero => simp [geom]
  | succ t ih => exact (geo_step hd t ih).2

lemma bit_geom {d : ℕ} (hd : 0 < d) (t i : ℕ) (h : i < d*t) :
    (geom d t).testBit i = true ↔ d ∣ i := by
  induction t generalizing i with
  | zero => simp at h
  | succ t ih =>
    rw [(geo_step hd t (geo_prod hd t)).1,
      Nat.testBit_two_pow_mul_add _ (Nat.one_lt_two_pow hd.ne')]
    by_cases lt : i < d
    · rw [ite_eq_left lt,Nat.testBit_one_eq_true_iff_self_eq_zero]
      constructor
      · rintro rfl; exact dvd_zero _
      · intro dv
        by_contra n
        exact lt.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero n) dv)
    rw [Nat.mul_succ] at h
    rw [ite_eq_right lt,ih _ (by omega), Nat.dvd_sub_iff_left (by omega : d ≤ i) (dvd_refl _)]

lemma offset_spec {A d n : ℕ} (hd : 0 < d) (ha : A=0 ∨ 2*d ≤ A) :
    offset A d ≤ n ∧ d ∣ n - offset A d ↔ 2*d ≤ A+n ∧ d ∣ A+n := by
  by_cases a : A=0
  · simp only [offset,a,ite_true,zero_add]
    by_cases e : 2*d ≤ n
    · rw [Nat.dvd_sub_iff_left e (dvd_mul_left _ _)]
    simp [e]
  have r : 2*d ≤ A := ha.resolve_left a
  have l : offset A d < d := by simp only [offset,ite_eq_right a]; omega
  have dv : d ∣ A+offset A d := by
    have b := Nat.mod_add_div (A-1) d
    have t := Nat.mod_lt (A-1) hd
    refine ⟨(A-1)/d+1,?_⟩
    simp only [offset,ite_eq_right a,Nat.mul_succ]
    omega
  by_cases lo : offset A d ≤ n
  · rw [← Nat.add_sub_add_left A n (offset A d), Nat.dvd_sub_iff_left (by omega) dv]
    exact ⟨fun h => ⟨by omega,h.2⟩,fun h => ⟨lo,h.2⟩⟩
  constructor
  · exact fun h => (lo h.1).elim
  rintro ⟨_,e⟩
  have k : d ∣ offset A d - n := by
    rw [← Nat.add_sub_add_left A]
    exact Nat.dvd_sub dv e
  have := Nat.le_of_dvd (by omega : 0 < offset A d - n) k
  omega

lemma bit_strike {A M d n : ℕ} (hd : 0 < d) (ha : A=0 ∨ 2*d ≤ A) (hi : n ≤ M) :
    (strike A M d).testBit n = true ↔ 2*d ≤ A+n ∧ d ∣ A+n := by
  have t := Nat.lt_mul_div_succ M hd
  rw [strike, Nat.testBit_shiftLeft, Bool.and_eq_true,decide_eq_true_eq,
    bit_geom hd _ _ (by omega),offset_spec hd ha]

lemma bit_union (f : ℕ → ℕ) (k n : ℕ) :
    (union f k).testBit n = true ↔ ∃ j < k, (f j).testBit n = true := by
  induction k with
  | zero => simp [union]
  | succ k ih =>
    rw [union,Nat.testBit_or,Bool.or_eq_true,ih]
    constructor
    · rintro (⟨j,h,t⟩|e)
      · exact ⟨j,by omega,t⟩
      · exact ⟨k,by omega,e⟩
    rintro ⟨j,h,t⟩
    by_cases e : j=k
    · subst j; exact .inr t
    exact .inl ⟨j,by omega,t⟩

lemma no_div {b v : ℕ} (cap : v < (b+1)^2) :
    Nat.Prime v ↔ 2 ≤ v ∧ ¬∃ j < b-1, 2*(j+2) ≤ v ∧ j+2 ∣ v := by
  constructor
  · intro pv
    refine ⟨pv.two_le,?_⟩
    rintro ⟨j,_,l,d⟩
    rcases (Nat.dvd_prime pv).mp d with u | u <;> omega
  rintro ⟨lo,h⟩
  by_contra bad
  have p := Nat.minFac_prime (show v ≠ 1 by omega)
  have e := Nat.minFac_sq_le_self (by omega : 0 < v) bad
  have le : Nat.minFac v ≤ b := by
    by_contra t
    exact cap.not_ge ((Nat.pow_le_pow_left (show b+1 ≤ Nat.minFac v by omega) 2).trans e)
  have pl := p.two_le
  have u : 2 * v.minFac ≤ v := by
    rw [pow_two] at e
    exact (Nat.mul_le_mul_right _ pl).trans e
  refine h ⟨v.minFac-2,by omega,?_⟩
  rw [Nat.sub_add_cancel pl]
  exact ⟨u,Nat.minFac_dvd v⟩

theorem bit_table {A M b n : ℕ} (ha : A=0 ∨ 2*b ≤ A) (cap : A+M < (b+1)^2) :
    (table A M b).testBit n = true ↔ n ≤ M ∧ Nat.Prime (A+n) := by
  have e (z y : ℕ) : (z &&& (z ^^^ y)).testBit n = true ↔
      z.testBit n = true ∧ ¬ y.testBit n = true := by
    rw [Nat.testBit_and,Nat.testBit_xor]
    cases z.testBit n <;> cases y.testBit n <;> decide
  unfold table
  simp only [e,bit_interval,bit_union]
  by_cases hi : n ≤ M
  · have x : (∃ j < b-1, (strike A M (j+2)).testBit n = true) ↔
       ∃ j < b-1, 2*(j+2) ≤ A+n ∧ j+2 ∣ A+n := by
      apply exists_congr
      intro j
      by_cases h : j < b-1
      · rw [bit_strike (by omega : 0 < j+2) (by omega : A=0 ∨ 2*(j+2) ≤ A) hi]
      simp [h]
    rw [x,no_div (by omega : A+n < (b+1)^2)]
    exact ⟨fun h => ⟨hi,by have := h.1.1; omega,h.2⟩,
      fun h => ⟨⟨by have := h.2.1; omega,hi⟩,h.2.2⟩⟩
  simp [hi]

theorem bit_cover {A M b n a r : ℕ} (ha : A=0 ∨ 2*b ≤ A) (cap : A+M < (b+1)^2)
    (lo : A=0 ∨ r ≤ n) (hi : n+r ≤ M) :
    (cover (table A M b) a r).testBit n = true ↔
      ∃ h, a ≤ h ∧ h ≤ r ∧ Nat.Prime (A+n-h) ∧ Nat.Prime (A+n+h) := by
  rw [cover,bit_union]
  simp only [pair,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight,decide_eq_true_eq,bit_table ha cap]
  constructor
  · rintro ⟨j,h,⟨l,_,p⟩,_,q⟩
    refine ⟨j+a,by omega,by omega,?_,?_⟩
    · rwa [show A+n-(j+a)=A+(n-(j+a)) by omega]
    rwa [show A+n+(j+a)=A+(j+a+n) by omega]
  rintro ⟨h,l,u,p,q⟩
  have t := p.two_le
  have nh : h ≤ n := by omega
  refine ⟨h-a,by omega,?_⟩
  rw [Nat.sub_add_cancel l, ← Nat.add_sub_assoc nh]
  exact ⟨⟨nh,by omega,p⟩,by omega, by rwa [show A+(h+n)=A+n+h by omega]⟩

#print axioms bit_table
#print axioms bit_cover
end BitCenter
