import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith

namespace Example6296
set_option maxHeartbeats 0
set_option maxRecDepth 24000

def rough (b x : ℕ) : Bool := Nat.gcd x (Nat.factorial b) == 1
def V := ((List.range 309).map (fun i => i+2994)).filter (rough 18)
def pairlist : List (ℕ × ℕ) :=
  [(3019,3277),(3037,3259),(3067,3229),(3079,3217),(3103,3193),(3109,3187),(3127,3169)]
def ends := pairlist.flatMap (fun p => [p.1,p.2])
def rest := V.filter (fun x => !rough 18 (6296-x))
def rows := ends ++ rest
def bad (x : ℕ) := !rough 57 x

-- No precomputed primality information is used in the two counting inequalities.
def hit (d x : ℕ) : ℤ := if (6296-x)%d = 0 then 1 else 0
def del (J : ℕ → Bool) (x : ℕ) : ℤ := if J x then 1 else 0
def mass (J : ℕ → Bool) (L : List ℕ) := (L.map (del J)).sum
def M (J : ℕ → Bool) (d : ℕ) (L : List ℕ := rows) :=
  (L.map (fun x => del J x * hit d x)).sum
def c (x : ℕ) : ℤ := 2*hit 3 x + hit 5 x + hit 7 x - hit 9 x +
  hit 11 x + hit 13 x - hit 15 x + hit 17 x - hit 21 x
def h (x : ℕ) : ℤ := hit 3 x + hit 7 x + hit 11 x + hit 17 x - 2*hit 21 x
def price (J : ℕ → Bool) (f : ℕ → ℤ) (L : List ℕ) :=
  (L.map (fun x => del J x * f x)).sum
def waste (f : ℕ → ℤ) (k : ℤ) (L : List ℕ) :=
  (L.map (fun x => max 0 (f x - k))).sum

theorem shape : (∀ x ∈ V, rows.count x = 1) ∧ (∀ x ∈ rows, V.count x = 1) ∧
    (V.filter (fun x => x < 3148 && rough 18 (6296-x))).map (fun x => (x,6296-x))
      = pairlist ∧ V.length = 55 := by decide +kernel

lemma total (J : ℕ → Bool) (f : ℕ → ℤ) (k : ℤ) (L : List ℕ) :
    price J f L ≤ k * mass J L + waste f k L := by
  induction L with
  | nil => simp [price,mass,waste]
  | cons x xs ih =>
    simp only [price,mass,waste,List.map_cons,List.sum_cons,mul_add] at ih ⊢
    have s : del J x * f x ≤ k * del J x + max 0 (f x - k) := by
      cases hx : J x <;> simp [del,hx]; omega
    omega

lemma zero (J : ℕ → Bool) (f : ℕ → ℤ) (L : List ℕ) (e : ∀ x ∈ L, f x = 0) :
    price J f L = 0 := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    have ex := e x (by simp)
    have t := ih (fun y hy => e y (by simp [hy]))
    simp [price,ex] at t ⊢
    exact t

lemma costs (J : ℕ → Bool) (L : List ℕ) :
    price J c L =
      2*M J 3 L + M J 5 L + M J 7 L - M J 9 L + M J 11 L +
      M J 13 L - M J 15 L + M J 17 L - M J 21 L ∧
    price J h L = M J 3 L + M J 7 L + M J 11 L + M J 17 L - 2*M J 21 L := by
  induction L with
  | nil => simp [price,M]
  | cons x xs ih =>
    simp only [price,M,List.map_cons,List.sum_cons,c,h,mul_add,mul_sub,mul_left_comm (del J x) 2]
      at ih ⊢
    constructor <;> omega

lemma jointLe (J : ℕ → Bool) (L : List ℕ) : M J 21 L ≤ M J 7 L := by
  induction L with
  | nil => exact le_refl _
  | cons x xs ih =>
    have h7 : (6296-x)%21=0 → (6296-x)%7=0 := by omega
    have a : del J x * hit 21 x ≤ del J x * hit 7 x := by
      cases hx : J x <;> simp [del,hx,hit]; split_ifs <;> omega
    simp only [M,List.map_cons,List.sum_cons] at ih ⊢
    omega

def data (J : ℕ → Bool) : Prop :=
  mass J rows = 20 ∧ M J 3 = 11 ∧ M J 5 = 4 ∧ M J 7 = 4 ∧ M J 9 = 1 ∧
  M J 11 = 4 ∧ M J 13 = 2 ∧ M J 15 = 3 ∧ M J 17 = 2
instance (J : ℕ → Bool) : Decidable (data J) := by unfold data; infer_instance

theorem tradeoffs (J : ℕ → Bool) (a : data J) :
    2 * mass J ends ≤ 10 + M J 21 ∧ mass J ends ≤ 2 + 2 * M J 21 ∧ M J 21 ≤ 4 := by
  have s := costs J rows
  have b := total J c 2 rest
  have d := total J h 1 rest
  have h0 : ∀ x ∈ ends, h x = 0 := by decide +kernel
  have c0 : ∀ x ∈ ends, c x = 0 := by decide +kernel
  have z : waste c 2 rest = 4 ∧ waste h 1 rest = 3 := by decide +kernel
  have t (f : ℕ → ℤ) : price J f rows = price J f ends + price J f rest := by
    simp [price,rows]
  rw [t c,t h,zero J _ _ h0,zero J _ _ c0] at s
  have v : mass J rows = mass J ends + mass J rest := by simp [mass,rows]
  have u := jointLe J rows
  unfold data at a
  omega

def survive (J : ℕ → Bool) (L : List (ℕ × ℕ) := pairlist) :=
  (L.filter (fun p => !J p.1 && !J p.2)).length

lemma cover (J : ℕ → Bool) (L : List (ℕ × ℕ)) :
    (L.length : ℤ) ≤ survive J L + mass J (L.flatMap (fun p => [p.1,p.2])) := by
  induction L with
  | nil => simp [survive,mass]
  | cons p ps ih =>
    cases hx : J p.1 <;> cases hy : J p.2 <;>
      simp [mass,del,survive,hx,hy] at ih ⊢ <;> omega

theorem atLeastOne (J : ℕ → Bool) (a : data J) (m : M J 21 % 2 = 1) : 1 ≤ survive J := by
  have t := tradeoffs J a
  have s := cover J pairlist
  rw [show pairlist.length = 7 by decide] at s
  unfold ends at t
  omega

theorem atLeastThree (J : ℕ → Bool) (a : data J) (m : M J 21 = 1) : 3 ≤ survive J := by
  have t := tradeoffs J a
  have s := cover J pairlist
  rw [show pairlist.length = 7 by decide] at s
  unfold ends at t
  omega

theorem measured : data bad ∧ M bad 21 = 1 := by decide +kernel

def move (add keep : List ℕ) (x : ℕ) := add.contains x || (bad x && !keep.contains x)
def kill := move [2999,3019,3037,3067,3079,3083,3109,3167,3271]
  [3013,3097,3139,3151,3173,3193,3233,3239,3277]
def one := move [2999,3011,3019,3037,3041,3067,3079,3109]
  [3013,3071,3097,3127,3131,3173,3193,3277]
def three := move [3019,3037,3067,3079] [3103,3127,3193,3277]
theorem sharp : (data kill ∧ M kill 21 = 4 ∧ survive kill = 0) ∧
    (data one ∧ M one 21 = 3 ∧ survive one = 1) ∧
    (data three ∧ M three 21 = 1 ∧ survive three = 3) := by decide +kernel

lemma truePrime (x : ℕ) (hx : 1 < x) (hu : x < 58^2) (hb : bad x = false) : x.Prime := by
  have eq : Nat.gcd x (Nat.factorial 57) = 1 := by simpa [bad,rough] using hb
  by_contra no
  have p := Nat.minFac_prime (show x ≠ 1 by omega)
  have lt : Nat.minFac x ≤ 57 := by
    by_contra large
    have le := Nat.pow_le_pow_left (show 58 ≤ Nat.minFac x by omega) 2
    exact hu.not_ge (le.trans (Nat.minFac_sq_le_self (by omega) no))
  have dv := Nat.dvd_gcd (Nat.minFac_dvd x) (Nat.dvd_factorial p.pos lt)
  rw [eq] at dv
  exact p.not_dvd_one dv

theorem actual : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 6296 := by
  have s := atLeastOne bad measured.1 (by rw [measured.2]; decide)
  obtain ⟨⟨p,q⟩,e⟩ := List.exists_mem_of_length_pos (show 0 < _ from s)
  obtain ⟨m,j⟩ := List.mem_filter.mp e
  have a : ∀ v ∈ pairlist, 1<v.1 ∧ v.1<v.2 ∧ v.2<58^2 ∧ v.1+v.2=6296 := by decide +kernel
  have r := a (p,q) m
  simp at j r
  exact ⟨p,q,truePrime _ r.1 (by omega) j.1,truePrime _ (by omega) r.2.2.1 j.2,
    r.2.1,r.2.2.2⟩

#print axioms shape
#print axioms tradeoffs
#print axioms atLeastOne
#print axioms atLeastThree
#print axioms sharp
#print axioms actual
end Example6296
