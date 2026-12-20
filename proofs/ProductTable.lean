import CTen

namespace Coarse.ProductTable
open Finset
noncomputable section


def rough (z a : ℕ) : Prop :=
  2 ≤ a ∧ z < a ∧ ∀ d : ℕ, 2≤d → d≤z → ¬ d ∣ a

open Classical in
def ways (z x : ℕ) :=
  ((range (x+1)) ×ˢ (range (x+1))).filter fun e =>
    rough z e.1 ∧ rough z e.2 ∧ e.1≤e.2 ∧ e.1*e.2=x

def raw (z i : ℕ) : ℤ := (ways z (2*i+1)).card
def once (z i : ℕ) : ℤ := if (ways z (2*i+1)).Nonempty then 1 else 0

def excess (N z : ℕ) (f : ℕ → ℤ) :=
  conv (N/2) (N/2-1) (pass z) (pass z) - 2*conv (N/2) (N/2-1) f (pass z)

def surplus (N z : ℕ) := excess N z (raw z)
def uniqueSurplus (N z : ℕ) := excess N z (once z)

open Classical in
lemma factors {z a b x : ℕ} (h : (a,b) ∈ ways z x) :
    rough z a ∧ rough z b ∧ a≤b ∧ a*b=x := (mem_filter.mp h).2

lemma closed {z a b : ℕ} (x : rough z a) (y : rough z b) : rough z (a*b) := by
  have l : a≤a*b := Nat.le_mul_of_pos_right a (by have := y.1;omega)
  refine ⟨x.1.trans l, x.2.1.trans_le l,?_⟩
  intro d low high dv
  have p := Nat.minFac_prime (by omega : d≠1)
  have cap := (Nat.le_of_dvd (by omega : 0<d) (Nat.minFac_dvd d)).trans high
  rcases p.dvd_mul.mp ((Nat.minFac_dvd d).trans dv) with e|e
  · exact x.2.2 _ p.two_le cap e
  exact y.2.2 _ p.two_le cap e

lemma child {z i a : ℕ} (h : admissible z i) (dv : a ∣ 2*i+1)
    (l : 2≤a) (b : a<2*i+1) : rough z a := by
  have k : z<a := by
    by_contra! e
    have := h.2 _ l e dv
    omega
  refine ⟨l,k,?_⟩
  intro d low high eq
  have := h.2 d low high (eq.trans dv)
  omega

open Classical in
lemma packable {z i a b : ℕ} (h : admissible z i) (u : a<2*i+1)
    (v : b<2*i+1) (ab : a*b=2*i+1) (le : a≤b) : (a,b) ∈ ways z (2*i+1) := by
  have l : 2≤a := by
    by_contra! no
    rcases (by omega : a=0 ∨ a=1) with e|e
    · rw [e,zero_mul] at ab
      omega
    rw [e,one_mul] at ab
    omega
  have da : a ∣ 2*i+1 := ⟨b,ab.symm⟩
  have db : b ∣ 2*i+1 := ⟨a,by rw [Nat.mul_comm b,ab]⟩
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,
    child h da l u,child h db (by omega) v,le,ab⟩

theorem generated (z i : ℕ) :
    (ways z (2*i+1)).Nonempty ↔ admissible z i ∧ ¬Nat.Prime (2*i+1) := by
  constructor
  · rintro ⟨⟨a,b⟩,m⟩
    obtain ⟨x,y,_,ab⟩ := factors m
    have t := closed x y
    rw [ab] at t
    refine ⟨⟨by have := t.1;omega,fun d l h dvd => False.elim (t.2.2 d l h dvd)⟩,?_⟩
    have lt : a < a*b := by
      simpa using Nat.mul_lt_mul_of_pos_left (show 1<b by have := y.1;omega)
        (show 0<a by have := x.1;omega)
    rw [ab] at lt
    exact Nat.not_prime_of_dvd_of_lt (show a ∣ 2*i+1 from ⟨b,ab.symm⟩) x.1 lt
  rintro ⟨h,no⟩
  obtain ⟨a,b,u,v,ab⟩ := (Nat.not_prime_iff_exists_mul_eq (by have := h.1;omega)).mp no
  rcases le_total a b with le|le
  · exact ⟨_,packable h u v ab le⟩
  exact ⟨_,packable h v u (by rwa [Nat.mul_comm]) le⟩

lemma as_once (z : ℕ) : once z = loss z := by
  funext i
  rw [once,loss_bit]
  by_cases a : (ways z (2*i+1)).Nonempty
  · rw [ite_eq_left a,ite_eq_left ((generated z i).mp a)]
  rw [ite_eq_right a,ite_eq_right (mt (generated z i).mpr a)]

theorem deduplicated (N z : ℕ) : uniqueSurplus N z = margin N z := by
  rw [uniqueSurplus,excess,as_once,margin,one_end]

lemma atom {z a b : ℕ} (ha : rough z a) (hb : rough z b) (t : a*b<(z+1)^3) : a.Prime := by
  by_contra bad
  have p := Nat.minFac_prime (show a≠1 by have := ha.1;omega)
  have m : z+1≤a.minFac := by
    by_contra! no
    exact ha.2.2 _ p.two_le (by omega) (Nat.minFac_dvd _)
  have sq := (Nat.pow_le_pow_left m 2).trans
    (Nat.minFac_sq_le_self (by have := ha.1;omega) bad)
  have bound := Nat.mul_le_mul sq (show z+1 ≤ b by have := hb.2.1;omega)
  rw [pow_succ] at t
  omega

lemma order_eq {a b c d : ℕ} (pa : a.Prime) (pc : c.Prime) (pd : d.Prime)
    (x : a≤b) (y : c≤d) (e : a*b=c*d) : a=c ∧ b=d := by
  have div : a ∣ c*d := ⟨b,e.symm⟩
  have u : a=c := by
    rcases pa.dvd_mul.mp div with t|t
    · exact (Nat.dvd_prime pc).mp t |>.resolve_left pa.ne_one
    have k := (Nat.dvd_prime pd).mp t |>.resolve_left pa.ne_one
    rw [← k,Nat.mul_comm c] at e
    have := Nat.eq_of_mul_eq_mul_left pa.pos e
    omega
  rw [← u] at e
  exact ⟨u,Nat.eq_of_mul_eq_mul_left pa.pos e⟩

theorem unique {z x : ℕ} (t : x<(z+1)^3) : (ways z x).card≤1 := by
  apply card_le_one.mpr
  rintro ⟨a,b⟩ e ⟨c,d⟩ f
  obtain ⟨ha,hb,l,u⟩ := factors e
  obtain ⟨hc,hd,m,v⟩ := factors f
  have p := atom ha hb (by rwa [u])
  have q := atom hc hd (by rwa [v])
  have r := atom hd hc (by rwa [Nat.mul_comm,v])
  obtain ⟨rfl,rfl⟩ := order_eq p q r l m (u.trans v.symm)
  rfl

lemma same {z i : ℕ} (h : 2*i+1<(z+1)^3) : raw z i = once z i := by
  have t := unique h
  unfold raw once
  simp only [← card_pos]
  split <;> omega

theorem cubic {N z : ℕ} (wide : N<(z+1)^3) : surplus N z = margin N z := by
  rw [← deduplicated,surplus,uniqueSurplus,excess,excess]
  congr 2
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [same (by omega : 2*i+1<(z+1)^3)]

theorem conservative (N z : ℕ) : surplus N z ≤ margin N z := by
  rw [← deduplicated,surplus,uniqueSurplus,excess,excess]
  apply sub_le_sub_left
  apply mul_le_mul_of_nonneg_left _ (by decide : (0:ℤ) ≤ 2)
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  split
  · apply mul_le_mul_of_nonneg_right
    · unfold once raw
      simp only [← card_pos]
      split <;> omega
    rcases pass_bit z j with e|e <;> omega
  exact le_rfl

theorem forced {N z : ℕ} (ev : Even N) (lo : 6≤N) (pos : 0<surplus N z) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=N := by
  have h := pos.trans_le ((conservative N z).trans (margin_le ev lo z))
  obtain ⟨p,hp⟩ := card_pos.mp (by omega : 0<(ordered N).card)
  obtain ⟨m,l,r⟩ := mem_filter.mp hp
  have := mem_Icc.mp m
  exact ⟨p,N-p,l,r,by omega⟩

#print axioms generated
#print axioms deduplicated
#print axioms unique
#print axioms cubic
#print axioms conservative
#print axioms forced
end
end Coarse.ProductTable
