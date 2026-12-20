import CubeData
import CTen

namespace Coarse.Cube
open BitCenter Finset

def rate : ℕ → List Cut → ℕ → ℤ
  | _,[],_ => 0
  | lo,t::cs,i => initRun t.stop t.price i - initRun lo t.price i + rate t.stop cs i

def cert (i c k : ℕ) :=
  2≤c ∧ c≤100000 ∧ (499999≤i → 5548≤c) ∧ 2^k≤(2*i+2)^128 ∧
    (i≠495 → (2*i+2)*1280000^2 < c*(6931*k)^2)

def guarantee (i : ℕ) := ∀ z : ℕ, 2*i+2 < (z+1)^3 →
  ∃ c k : ℕ, cert i c k ∧ (c:ℤ) ≤ margin (2*i+2) z

lemma before {lo m i : ℕ} {cs : List Cut} (t : tableOk m lo cs = true) (h : i<lo) :
    rate lo cs i = 0 := by
  induction cs generalizing lo with
  | nil => rfl
  | cons x xs ih =>
    rw [tableOk,Bool.and_eq_true,decide_eq_true_eq] at t
    rw [rate,ih t.2 (by omega)]
    unfold initRun
    split_ifs <;> omega

lemma inside {lo m i : ℕ} {cs : List Cut} (t : tableOk m lo cs = true) (l : lo≤i) (h : i<m) :
    ∃ c k : ℕ, cert i c k ∧ (c:ℤ) = rate lo cs i := by
  induction cs generalizing lo with
  | nil => rw [tableOk,decide_eq_true_eq] at t; omega
  | cons x xs ih =>
    rw [tableOk,Bool.and_eq_true,decide_eq_true_eq] at t
    obtain ⟨⟨s,_,pay,cap,tier,log,alt⟩,tail⟩ := t
    rw [rate]
    by_cases a : i<x.stop
    · rw [before tail a]
      refine ⟨x.price,x.k,⟨pay,cap,by omega,?_,?_⟩,?_⟩
      · exact log.trans (Nat.pow_le_pow_left (by omega) 128)
      · intro bad
        rcases alt with b|b
        · exact (Nat.mul_le_mul_right (1280000^2) (show 2*i+2≤2*x.stop by omega)).trans_lt b
        omega
      unfold initRun
      split_ifs <;> omega
    obtain ⟨c,k,v,e⟩ := ih tail (by omega)
    refine ⟨c,k,v,?_⟩
    unfold initRun
    split_ifs <;> omega

lemma limits {lo m : ℕ} {cs : List Cut} (t : tableOk m lo cs = true) (i : ℕ) :
    0≤rate lo cs i ∧ rate lo cs i≤100000 := by
  induction cs generalizing lo with
  | nil => rw [rate];norm_num
  | cons x xs ih =>
    rw [tableOk,Bool.and_eq_true,decide_eq_true_eq] at t
    rw [rate]
    by_cases a : i<x.stop
    · rw [before t.2 a]
      unfold initRun
      split_ifs <;> omega
    have := ih t.2
    unfold initRun
    split_ifs <;> omega

lemma val_sub (d n : ℕ) (u v : ℕ → ℤ) :
    value d n u - value d n v = value d n (fun i => u i - v i) := by
  unfold value
  simp only [sub_mul,sum_sub_distrib]

lemma off_val {m lo : ℕ} {ts : List Cut} (ok : tableOk m lo ts=true) :
    offset lo ts = value 24 (2*m) (rate lo ts) := by
  induction ts generalizing lo with
  | nil => simp [value,offset,rate]
  | cons t ts ih =>
    rw [tableOk,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [offset, val_pre (n:=2*m) (by omega : t.stop≤2*m),
        val_pre (n:=2*m) (by omega : lo≤2*m), ih ok.2, val_sub, val_add]
    rfl

noncomputable def digits (m z lo : ℕ) (ts : List Cut) (i : ℕ) :=
    8388608-rate lo ts i+score m i z

lemma data_val {m z b lo : ℕ} {ts : List Cut} (ok : tableOk m lo ts=true)
    (cap : m≤5000000) (prime : 2*m≤(b+1)^2) :
    word m z b lo ts = (value 24 (2*m) (digits m z lo ts)).toNat := by
  have a := product_score (m:=m) (k:=23) (b:=b) (by norm_num;omega) prime z
  unfold word
  dsimp only
  rw [a,geom_val (by decide : 0<24),off_val ok,val_sub,val_add]
  rfl

lemma sized {m z lo : ℕ} {ts : List Cut} (ok : tableOk m lo ts=true)
    (cap : m≤5000000) : fits 24 (2*m) (digits m z lo ts) := by
  intro i _
  have := score_range m i z
  have := limits ok i
  unfold digits
  norm_num
  omega

lemma checked {m z b lo i : ℕ} {ts : List Cut} (ok : tableOk m lo ts=true)
    (cap : m≤5000000) (prime : 2*m≤(b+1)^2)
    (h : word m z b lo ts &&& mask lo m = mask lo m)
    (low : lo≤i) (high : i<m) : rate lo ts i≤score m i z := by
  have t : (mask lo m).testBit (24*i+23) = true := by
    rw [mask,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨by omega,?_⟩
    rw [bit_geom (by decide : 0<24) (m-lo) _ (by omega)]
    omega
  rw [← h,Nat.testBit_and,Bool.and_eq_true] at t
  have a := t.1
  rw [data_val ok cap prime,
    read_in (sized ok cap) (by omega : i<2*m) (by decide : 23<24)] at a
  have bnd := Nat.ge_two_pow_of_testBit a
  unfold digits at bnd
  norm_num at bnd
  omega

lemma single {r : Batch} (h : test r=true) {n : ℕ} (low : r.start≤n) (high : n<r.size) :
    guarantee n := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨_,cap,p,q⟩,t⟩,v⟩ := h
  obtain ⟨c,k,hc,e⟩ := inside t low high
  intro z hz
  have zz : r.z≤z := by
    by_contra bad
    have a := Nat.pow_le_pow_left (show z+1≤r.z by omega) 3
    omega
  refine ⟨c,k,hc,?_⟩
  rw [e,to_score rfl high]
  exact (checked t cap p v low high).trans (increasing _ _ zz)

theorem runs {lo m n : ℕ} {rs : List Batch} (ok : run m lo rs=true)
    (low : lo≤n) (high : n<m) : guarantee n := by
  induction rs generalizing lo with
  | nil => rw [run,decide_eq_true_eq] at ok; omega
  | cons r rs ih =>
    simp only [run,Bool.and_eq_true,decide_eq_true_eq] at ok
    by_cases h : n<r.size
    · exact single ok.1.2 (by omega) h
    exact ih ok.2 (by omega)

theorem digit_at {m z b i : ℕ} (cap : m≤5000000) (p : 2*m≤(b+1)^2) (h : i<m) :
    (digit m z b i:ℤ) = 8388608+margin (2*i+2) z := by
  have ok : tableOk m m []=true := by simp [tableOk]
  have a := sized (z:=z) ok cap i (by omega)
  have e : digit m z b i = (digits m z m [] i).toNat := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [digit, Nat.shiftLeft_eq, one_mul,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
    by_cases hr : r<24
    · rw [data_val ok cap p,read_in (sized ok cap) (by omega : i<2*m) hr]
      simp [hr]
    have t : (digits m z m [] i).toNat < 2^24 := by norm_num at a ⊢; omega
    rw [Nat.testBit_lt_two_pow (t.trans_le (Nat.pow_le_pow_right (by decide) (by omega : 24≤r)))]
    simp [hr]
  rw [e,Int.toNat_of_nonneg a.1,to_score rfl h]
  simp [digits,rate]

#print axioms runs
#print axioms digit_at
end Coarse.Cube
