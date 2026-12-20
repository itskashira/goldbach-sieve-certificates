-- The generator prepends MillionCore.lean before this code.
open Million
namespace PairRange

def Gol (N : ℕ) : Prop :=
  ∃ x : ℕ, N/3 < x ∧ x ≤ N/2 ∧ x ≤ N/3+1260 ∧ Nat.Prime x ∧ Nat.Prime (N-x)

def bound (N : ℕ) : ℕ :=
  if 36000 < N then 816 else if 1600 < N then 160 else if 380 < N then 32 else 16

def off (N t : ℕ) := N/3+1+2*t+N/3%2

-- 1 + the third-order Bonferroni lower bound, tabulated for speed.
def score (k : ℕ) : ℕ := if k = 0 then 2 else if k = 4 then 0 else 1

lemma third_order (k : ℕ) (h : k ≤ 4) :
    score k + k + k.choose 3 = 2 + k.choose 2 := by
  interval_cases k <;> decide

def accept (N t : ℕ) : Bool :=
  let x := off N t
  let b := bound N
  decide (N/3 < x ∧ 1 < x ∧ x+2 ≤ N/2 ∧ x+2 ≤ N/3+1260 ∧ 1 < N-(x+2) ∧
          x+2 < (b+1)^2 ∧ N-x < (b+1)^2 ∧
          2 < score (hits N b b x) + score (hits N b b (x+2)))

lemma accepted (N t : ℕ) (h : accept N t = true) : Gol N := by
  unfold accept at h
  dsimp only at h
  let x := off N t
  let b := bound N
  obtain ⟨lo,x1,hi,cap,y1,x2,y2,win⟩ := of_decide_eq_true h
  have good (v : ℕ) (a : x ≤ v) (c : v ≤ x+2) (k : hits N b b v = 0) : Gol N := by
    obtain ⟨z,z'⟩ := Nat.add_eq_zero_iff.mp k
    refine ⟨v,lt_of_lt_of_le lo a,c.trans hi,c.trans cap,prime_of_zero b v (x1.trans_le a) ?_ z,
        prime_of_zero b (N-v) ?_ ?_ z'⟩
    · exact lt_of_le_of_lt c x2
    · exact lt_of_lt_of_le y1 (Nat.sub_le_sub_left c N)
    · exact lt_of_le_of_lt (Nat.sub_le_sub_left a N) y2
  by_cases h0 : hits N b b x = 0
  · exact good x le_rfl (by omega) h0
  by_cases h1 : hits N b b (x+2) = 0
  · exact good (x+2) (by omega) le_rfl h1
  change 2 < score (hits N b b x) + score (hits N b b (x+2)) at win
  simp only [score,h0,h1,↓reduceIte] at win
  split at win <;> split at win <;> omega

def batch (n code : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => accept (n+2*i) (code%1024) && batch n (code/1024) i

theorem batch_ok (n code k : ℕ) (h : batch n code k = true) :
    ∀ j, j < k → Gol (n+2*j) := by
  induction k generalizing code with
  | zero => intro j h; omega
  | succ i ih =>
    rw [batch,Bool.and_eq_true] at h
    intro j hj
    by_cases hji : j = i
    · subst j; exact accepted _ _ h.1
    · exact ih _ h.2 j (by omega)

def run (n : ℕ) : List ℕ → Bool
  | [] => true
  | code::rest => batch n code 128 && run (n+256) rest

def covers (a b : ℕ) := ∀ n, a ≤ n → n < b → n%2 = 0 → Gol n

theorem run_ok (a b : ℕ) (codes : List ℕ) (even : a%2 = 0)
    (size : b ≤ a+256*codes.length) (ok : run a codes = true) : covers a b := by
  induction codes generalizing a with
  | nil =>
    simp only [List.length_nil] at size
    intro n h1 h2 he
    omega
  | cons code rest ih =>
    rw [run,Bool.and_eq_true] at ok
    rw [List.length_cons,Nat.mul_succ] at size
    intro n h1 h2 he
    by_cases h : n<a+256
    · have e : n = a+2*((n-a)/2) := by omega
      exact e.symm ▸ batch_ok a code 128 ok.1 ((n-a)/2) (by omega)
    · exact ih (a+256) (by omega) (by omega) ok.2 n (by omega) h2 he

lemma combine {a b c : ℕ} (h1 : covers a b) (h2 : covers b c) : covers a c := by
  intro n u v e
  by_cases k : n<b
  · exact h1 n u k e
  · exact h2 n (by omega) v e

end PairRange
#print axioms PairRange.run_ok
#print axioms PairRange.third_order
