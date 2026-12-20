import CStretch
import Mathlib.Data.Finset.Prod

namespace Coarse
open Finset
noncomputable section
open Classical in

def pass (z i : ℕ) : ℤ := if admissible z i then 1 else 0
def good (i : ℕ) : ℤ := if Nat.Prime (2*i+1) then 1 else 0
def loss (z i : ℕ) : ℤ := pass z i - good i
def sign (z i : ℕ) : ℤ := 2*good i - pass z i
def conv (m n : ℕ) (u v : ℕ → ℤ) : ℤ :=
  ∑ i ∈ range m, ∑ j ∈ range m, if i+j=n then u i*v j else 0
def score (m n z : ℕ) := conv m n (sign z) (pass z)

lemma pass_bit (z i : ℕ) : pass z i=0 ∨ pass z i=1 := by
  unfold pass;split <;> simp

open Classical in
lemma loss_bit (z i : ℕ) :
    loss z i = if admissible z i ∧ ¬Nat.Prime (2*i+1) then 1 else 0 := by
  by_cases p : Nat.Prime (2*i+1)
  · simp [loss,pass,good,p,prime_admit p z]
  simp [loss,pass,good,p]

lemma sign_bit (z i : ℕ) : -1 ≤ sign z i ∧ sign z i ≤ 1 := by
  unfold sign
  by_cases p : Nat.Prime (2*i+1)
  · simp [pass,good,p,prime_admit p z]
  have := pass_bit z i
  simp only [good,ite_eq_right p]
  omega

lemma conv_comm (m n : ℕ) (u v : ℕ → ℤ) : conv m n u v = conv m n v u := by
  unfold conv
  rw [sum_comm]
  refine sum_congr rfl (fun i _ => sum_congr rfl fun j _ => ?_)
  rw [Nat.add_comm,mul_comm]

lemma conv_sub (m n : ℕ) (u w v : ℕ → ℤ) :
    conv m n (fun i => u i-w i) v = conv m n u v - conv m n w v := by
  unfold conv
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  split <;> ring

lemma conv_scale (m n : ℕ) (u v : ℕ → ℤ) (c : ℤ) :
    conv m n (fun i => c*u i) v = c * conv m n u v := by
  unfold conv
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  split <;> ring

theorem one_end (m n z : ℕ) :
    score m n z = conv m n (pass z) (pass z) - 2*conv m n (loss z) (pass z) := by
  have e : sign z = fun i => pass z i - 2*loss z i := by
    funext i
    unfold sign loss
    ring
  rw [score,e,conv_sub,conv_scale]

theorem score_exact (m n z : ℕ) :
    score m n z = conv m n good good - conv m n (loss z) (loss z) := by
  rw [one_end]
  have f (v : ℕ → ℤ) :
      conv m n (loss z) v = conv m n (pass z) v - conv m n good v :=
    conv_sub m n _ _ _
  rw [f,f,conv_comm m n (pass z) (loss z),conv_comm m n good (loss z),f,f,
      conv_comm m n (pass z) good]
  ring

lemma conv_mono (m n : ℕ) {u v : ℕ → ℤ} (h : ∀ i, 0 ≤ u i ∧ u i ≤ v i) :
    conv m n u u ≤ conv m n v v := by
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  split
  · exact mul_le_mul (h i).2 (h j).2 (h j).1 ((h i).1.trans (h i).2)
  exact le_rfl

theorem increasing (m n : ℕ) {z w : ℕ} (h : z ≤ w) :
    score m n z ≤ score m n w := by
  rw [score_exact,score_exact]
  apply sub_le_sub_left
  apply conv_mono
  intro i
  rw [loss_bit,loss_bit]
  split
  next a => rw [ite_eq_left ⟨admit_lower h a.1,a.2⟩];decide
  split <;> decide

theorem score_le (m n z : ℕ) : score m n z ≤ conv m n good good := by
  rw [score_exact]
  apply sub_le_self
  refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
  split
  · rw [loss_bit,loss_bit]; split <;> split <;> decide
  exact le_rfl

lemma single_conv (m n i : ℕ) (u v : ℕ → ℤ) :
    (∑ j ∈ range m, if i+j=n then u i*v j else 0) =
      if i≤n ∧ n-i<m then u i * v (n-i) else 0 := by
  by_cases a : i ≤ n ∧ n-i<m
  · rw [ite_eq_left a,sum_eq_single_of_mem (n-i) (mem_range.mpr a.2),ite_eq_left (by omega)]
    intro j _ ne
    rw [ite_eq_right (by omega)]
  rw [ite_eq_right a]
  apply sum_eq_zero
  intro j hj
  have := mem_range.mp hj
  rw [ite_eq_right (by omega)]

theorem score_range (m n z : ℕ) : -(m:ℤ) ≤ score m n z ∧ score m n z ≤ (m:ℤ) := by
  have a (i : ℕ) :
      -1 ≤ (∑ j ∈ range m, if i+j=n then sign z i*pass z j else 0) ∧
      (∑ j ∈ range m, if i+j=n then sign z i*pass z j else 0) ≤ 1 := by
    rw [single_conv]
    split
    · rcases pass_bit z (n-i) with e|e
      · simp [e]
      simpa [e] using sign_bit z i
    decide
  constructor
  · calc
      _ = ∑ _i ∈ range m, (-1:ℤ) := by simp
      _ ≤ _ := sum_le_sum fun i _ => (a i).1
  calc
    _ ≤ ∑ _i ∈ range m, (1:ℤ) := sum_le_sum fun i _ => (a i).2
    _ = _ := by simp

theorem conv_value (d m : ℕ) (u v : ℕ → ℤ) :
    value d m u * value d m v = value d (2*m) (fun n => conv m n u v) := by
  unfold value conv
  simp only [sum_mul,mul_sum]
  rw [sum_comm (s:=range m)]
  rw [sum_comm (s:=range (2*m))]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm (s:=range (2*m))]
  refine sum_congr rfl fun j hj => ?_
  have a := mem_range.mp hi
  have b := mem_range.mp hj
  rw [sum_eq_single_of_mem (i+j) (mem_range.mpr (by omega)),ite_eq_left rfl,pow_add]
  · ring
  intro t _ e
  rw [ite_eq_right (Ne.symm e),zero_mul]

lemma packed_pass {m k : ℕ} (l : m ≤ 2^k) (z : ℕ) :
    ((packed m k z : ℕ) : ℤ) = value 24 m (pass z) := by
  rw [packed_val l]
  apply sum_congr rfl
  intro i hi
  by_cases a : admissible z i
  · have t := (bit_tab m z i).mpr ⟨mem_range.mp hi,a⟩
    simp [digit,pass,t,a]
  have t : ¬(tab m z).testBit i = true := fun e => a ((bit_tab m z i).mp e).2
  simp [digit,pass,t,a]

lemma packed_good {m k b : ℕ} (l : m ≤ 2^k) (cap : 2*m ≤ (b+1)^2) :
    ((packed m k b : ℕ) : ℤ) = value 24 m good := by
  rw [packed_val l]
  apply sum_congr rfl
  intro i hi
  simp only [digit,good,full_tab cap,mem_range.mp hi,true_and]

theorem product_score {m k b : ℕ} (l : m ≤ 2^k) (cap : 2*m ≤ (b+1)^2) (z : ℕ) :
    (2*(packed m k b:ℤ) - packed m k z) * packed m k z =
      value 24 (2*m) (fun n => score m n z) := by
  rw [packed_good l cap,packed_pass l]
  have h : 2*value 24 m good - value 24 m (pass z) = value 24 m (sign z) := by
    unfold value sign
    rw [mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [h,conv_value]
  rfl

#print axioms one_end
#print axioms score_exact
#print axioms increasing
#print axioms score_range
#print axioms product_score
end
end Coarse
