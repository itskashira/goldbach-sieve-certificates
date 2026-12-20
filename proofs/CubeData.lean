import CSignal

namespace Coarse.Cube
open BitCenter

structure Cut where
  stop : ℕ
  price : ℕ
  k : ℕ

structure Batch where
  start : ℕ
  size : ℕ
  z : ℕ
  b : ℕ
  parts : List Cut

def tableOk (m : ℕ) : ℕ → List Cut → Bool
  | lo,[] => decide (lo=m)
  | lo,t::cs =>
      decide (lo<t.stop ∧ t.stop≤m ∧ 2≤t.price ∧ t.price≤100000 ∧
        (t.stop≤499999 ∨ 5548≤t.price) ∧
        2^t.k ≤ (2*lo+2)^128 ∧
        (2*t.stop*1280000^2 < t.price*(6931*t.k)^2 ∨ (lo=495 ∧ t.stop=496))) &&
      tableOk m t.stop cs

def offset : ℕ → List Cut → ℤ
  | _,[] => 0
  | lo,t::cs =>
    ((geom 24 t.stop*t.price:ℕ):ℤ) - ((geom 24 lo*t.price:ℕ):ℤ) + offset t.stop cs

def word (m z b lo : ℕ) (ts : List Cut) :=
  let v := packed m 23 z
  let p := packed m 23 b
  (((geom 24 (2*m)*8388608:ℕ):ℤ)-offset lo ts+(2*(p:ℤ)-v)*v).toNat

def mask (lo m : ℕ) := geom 24 (m-lo) <<< (24*lo+23)

def test (r : Batch) : Bool :=
  decide (r.start<r.size ∧ r.size≤5000000 ∧ 2*r.size≤(r.b+1)^2 ∧ r.z^3≤2*r.start+2) &&
  tableOk r.size r.start r.parts &&
  decide (word r.size r.z r.b r.start r.parts &&& mask r.start r.size = mask r.start r.size)

def run (endAt : ℕ) : ℕ → List Batch → Bool
  | lo, [] => decide (lo=endAt)
  | lo, r::rs => decide (lo=r.start) && test r && run endAt r.size rs

def digit (m z b i : ℕ) :=
  (word m z b m [] >>> (24*i)) % (1 <<< 24)

end Coarse.Cube
