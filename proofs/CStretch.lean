import CRadix
import COdd

namespace Coarse
open BitCenter

def expand (m d t : ℕ) :=
  let z := geom (24*d) (m/d+1)
  (t ||| (t <<< (23*d))) &&& ((z <<< d) - z)

def stretch (m : ℕ) : ℕ → ℕ → ℕ
  | 0,t => t
  | k+1,t => stretch m k (expand m (1 <<< k) t)

def packed (m k b : ℕ) := stretch m k (tab m b)

def slots (t d z : ℕ) : Prop :=
  ∀ g r, r<24*d → (z.testBit (24*d*g+r) = true ↔ r<d ∧ t.testBit (d*g+r) = true)

def short (t m : ℕ) := ∀ i, t.testBit i = true → i < m

lemma start_slots {t m d : ℕ} (s : short t m) (l : m ≤ d) : slots t d t := by
  intro g r _
  by_cases e : g=0
  · subst g
    simp only [mul_zero,zero_add]
    exact ⟨fun h => ⟨(s _ h).trans_le l,h⟩,And.right⟩
  have h := Nat.mul_le_mul_left d (show 1 ≤ g by omega)
  have u : d ≤ 24*d*g := by rw [mul_assoc];omega
  exact ⟨fun a => by have := s _ a; omega,fun a => by have := s _ a.2; omega⟩

lemma shift_source {t z d : ℕ} (hd : 0 < d) (inv : slots t (2*d) z)
    (g r : ℕ) (hr : r<d) :
    (z ||| (z <<< (23*d))).testBit (24*d*g+r) = true ↔ t.testBit (d*g+r) = true := by
  rw [Nat.testBit_or, Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
  rcases Nat.even_or_odd g with ⟨u,rfl⟩|⟨u,rfl⟩
  · rw [show 24*d*(u+u)=24*(2*d)*u by ring,show d*(u+u)=2*d*u by ring,
        inv u r (by omega)]
    have kill : ¬(23*d ≤ 24*(2*d)*u+r ∧ z.testBit (24*(2*d)*u+r-23*d)=true) := by
      rintro ⟨lo,b⟩
      cases u with
      | zero => simp only [mul_zero] at lo; omega
      | succ v =>
        have a : 24*(2*d)*(v+1)+r-23*d=24*(2*d)*v+(25*d+r) := by
          rw [Nat.mul_succ]
          omega
        rw [a,inv v (25*d+r) (by omega)] at b
        omega
    rw [or_iff_left kill,and_iff_right (by omega)]
  · rw [show 24*d*(2*u+1)+r=24*(2*d)*u+(24*d+r) by ring,
        show d*(2*u+1)+r=2*d*u+(d+r) by ring,inv u (24*d+r) (by omega)]
    have a : 24*(2*d)*u+(24*d+r)-23*d=24*(2*d)*u+(d+r) := by omega
    rw [a,inv u (d+r) (by omega),or_iff_right (by omega),and_iff_right (by omega),
        and_iff_right (by omega)]

lemma next_slots {t m d z : ℕ} (s : short t m) (hd : 0 < d) (inv : slots t (2*d) z) :
    slots t d (expand m d z) := by
  intro g r hr
  have e (u : ℕ) : (u <<< d) - u = u * (2^d-1) := by
    rw [Nat.shiftLeft_eq,Nat.mul_sub, Nat.mul_one]
  have high : 2^d-1 < 2^(24*d) :=
    (Nat.sub_lt (show 0 < (2:ℕ)^d by positivity) (by decide : 0<1)).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))
  unfold expand
  simp only [e,Nat.testBit_and,Bool.and_eq_true,read_geom (show 0<24*d by omega) _ _ high g hr,
    Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
  by_cases a : r < d
  · rw [shift_source hd inv g r a]
    constructor
    · exact fun h => ⟨a,h.1⟩
    rintro ⟨_,b⟩
    have j := s _ b
    have le : g ≤ m/d := (Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm];omega)
    exact ⟨b,by omega,a⟩
  simp [a]

theorem finish_slots {t m k z : ℕ} (s : short t m) (inv : slots t (2^k) z) :
    slots t 1 (stretch m k z) := by
  induction k generalizing z with
  | zero => exact inv
  | succ k ih =>
    rw [stretch,Nat.shiftLeft_eq,one_mul]
    rw [pow_succ'] at inv
    exact ih (next_slots s (by positivity) inv)

def digit (t i : ℕ) : ℤ := if t.testBit i then 1 else 0

theorem stretch_val {t m k : ℕ} (s : short t m) (l : m ≤ 2^k) :
    ((stretch m k t : ℕ) : ℤ) = value 24 m (digit t) := by
  have f : fits 24 m (digit t) := by
    intro i _
    unfold digit
    split <;> decide
  suffices a : stretch m k t = (value 24 m (digit t)).toNat by
    rw [a,Int.toNat_of_nonneg (value_range f).1]
  apply Nat.eq_of_testBit_eq
  intro i
  have r := Nat.mod_lt i (by decide : 0<24)
  have u := finish_slots (k:=k) s (start_slots s l) (i/24) (i%24) (by omega)
  simp only [mul_one,one_mul] at u
  have e : 24*(i/24)+i%24=i := by omega
  have v := read_bits f (i/24) r
  rw [e] at u v
  apply Bool.eq_iff_iff.mpr
  rw [u,v]
  by_cases rem : i%24=0
  · rw [rem,add_zero]
    by_cases h : t.testBit (i/24) = true
    · have j := s _ h
      simp [digit,h,j]
    simp [digit,h]
  by_cases h : t.testBit (i/24) = true
  · simp [digit,h,rem,Nat.testBit_one_eq_true_iff_self_eq_zero]
  simp [digit,h,rem]

theorem packed_val {m k : ℕ} (l : m ≤ 2^k) (b : ℕ) :
    ((packed m k b : ℕ) : ℤ) = value 24 m (digit (tab m b)) :=
  stretch_val (fun i h => ((bit_tab m b i).mp h).1) l

#print axioms finish_slots
#print axioms packed_val
end Coarse
