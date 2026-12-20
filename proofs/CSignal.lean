import CScore

namespace Coarse
open BitCenter Finset

def floorAt (i : ℕ) : ℤ :=
  if i<3 then 1 else if i<6000 then 2 else if i<499999 then 202
    else if i<4998772 then 1582 else 1583

def initRun (t c i : ℕ) : ℤ := if i<t then c else 0

lemma val_pre {n t : ℕ} (le : t≤n) (c : ℕ) :
    ((geom 24 t * c : ℕ) : ℤ) = value 24 n (initRun t c) := by
  rw [geom_val (by decide : 0<24)]
  unfold value initRun
  calc
    _ = ∑ i ∈ range t, (if i<t then (c:ℤ) else 0)*((2:ℤ)^24)^i := by
      apply sum_congr rfl
      intro i h
      rw [ite_eq_left (mem_range.mp h)]
    _ = _ := sum_subset (range_mono le) (by
      intro i _ no
      rw [ite_eq_right (fun h => no (mem_range.mpr h)),zero_mul])

lemma val_add (d n : ℕ) (u v : ℕ → ℤ) :
    value d n u + value d n v = value d n (fun i => u i + v i) := by
  unfold value
  simp only [add_mul,sum_add_distrib]

def bias : ℕ := geom 24 10000000 * 8387025 + geom 24 4998772 * 1 +
      geom 24 499999 * 1380 + geom 24 6000 * 200 + geom 24 3 * 1

lemma bias_val : (bias : ℤ) = value 24 10000000 (fun i => 8388608-floorAt i) := by
  unfold bias
  simp only [Nat.cast_add]
  rw [geom_val (by decide : 0<24) 10000000, val_pre (by decide : 4998772≤10000000),
    val_pre (by decide : 499999≤10000000),val_pre (by decide : 6000≤10000000),
    val_pre (by decide : 3≤10000000)]
  simp only [val_add]
  congr 1
  funext i
  unfold initRun floorAt
  split_ifs <;> omega

def signal (z : ℕ) :=
  let V := packed 5000000 23 z
  let P := packed 5000000 23 3162
  ((bias:ℤ)+(2*(P:ℤ)-V)*V).toNat

noncomputable def lane (z i : ℕ) : ℤ := 8388608-floorAt i+score 5000000 i z

lemma output_val (z : ℕ) :
    signal z = (value 24 10000000 (lane z)).toNat := by
  have a := product_score (m:=5000000) (k:=23) (b:=3162) (by decide) (by decide) z
  unfold signal
  dsimp only
  rw [a,bias_val,val_add]
  rfl

lemma valid_lane (z : ℕ) : fits 24 10000000 (lane z) := by
  intro i _
  have t := score_range 5000000 i z
  unfold lane floorAt
  norm_num
  split_ifs <;> omega

lemma high_bit (z : ℕ) {i : ℕ} (hi : i<10000000) :
    (signal z).testBit (24*i+23) = true ↔ floorAt i ≤ score 5000000 i z := by
  rw [output_val,read_in (valid_lane z) hi (by decide : 23<24)]
  have a := valid_lane z i hi
  constructor
  · intro h
    have t := Nat.ge_two_pow_of_testBit h
    unfold lane at t
    norm_num at t
    omega
  intro h
  apply Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt
  · unfold lane
    norm_num
    omega
  norm_num at a ⊢
  omega

def aim : ℕ := geom 24 4999998 <<< (24*2+23)
def passes (z : ℕ) : Prop := signal z &&& aim = aim

lemma from_pass {z : ℕ} (h : passes z) {i : ℕ} (lo : 2 ≤ i) (hi : i < 5000000) :
    floorAt i ≤ score 5000000 i z := by
  have t : aim.testBit (24*i+23) = true := by
    rw [aim,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨by omega,?_⟩
    rw [bit_geom (by decide : 0<24) 4999998 _ (by omega)]
    omega
  apply (high_bit z (show i < 10000000 by omega)).mp
  have ht := t
  unfold passes at h
  rw [← h,Nat.testBit_and,Bool.and_eq_true] at ht
  exact ht.1

def readLane (z i : ℕ) : ℕ := (signal z >>> (24*i)) % (1 <<< 24)

lemma digit_at (z : ℕ) {i : ℕ} (hi : i<10000000) :
    (readLane z i : ℤ) = lane z i := by
  have a := valid_lane z i hi
  suffices h : readLane z i = (lane z i).toNat by
    rw [h,Int.toNat_of_nonneg a.1]
  apply Nat.eq_of_testBit_eq
  intro r
  rw [readLane, Nat.shiftLeft_eq, one_mul,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  by_cases hr : r < 24
  · rw [output_val,read_in (valid_lane z) hi hr]
    simp [hr]
  have t : (lane z i).toNat < 2^24 := by norm_num at a ⊢; omega
  rw [Nat.testBit_lt_two_pow (t.trans_le (Nat.pow_le_pow_right (by decide) (by omega : 24≤r)))]
  simp [hr]

#print axioms high_bit
#print axioms digit_at
#print axioms from_pass
end Coarse
