module

public import SinSum.CoeffCode

@[expose] public section

/-! Finite rational arithmetic for constructing polynomial identity certificates.
Callers check each proposed certificate before relying on it. -/
namespace SinSum.Coeffs

def trim (xs : List ℚ) : List ℚ := (xs.reverse.dropWhile (· == 0)).reverse

def difference (a b : List ℚ) : List ℚ := trim (add a (scale (-1) b))

/-- Long division in ascending coefficient order. Each cancellation lowers the degree. -/
def divide (f g : List ℚ) : List ℚ × List ℚ := Id.run do
  let g := trim g
  let mut r := trim f
  let mut q := []
  if g.isEmpty then return (q,r)
  for _ in [:r.length] do
    if r.length < g.length then break
    let t := List.replicate (r.length-g.length) 0 ++ [r.getLast! / g.getLast!]
    q := add q t
    r := difference r (mul t g)
  return (trim q,r)

/-- The monic gcd together with Bézout coefficients. -/
def euclid (f g : List ℚ) : List ℚ × List ℚ × List ℚ := Id.run do
  let mut r := trim f
  let mut v := trim g
  let mut a := [1]
  let mut b := []
  let mut c := []
  let mut d := [1]
  for _ in [:f.length+g.length+1] do
    if v.isEmpty then break
    let (q,w) := divide r v
    let u := difference a (mul q c)
    let z := difference b (mul q d)
    r := v
    v := w
    a := c
    b := d
    c := u
    d := z
  let lc := r.getLast?.getD 1
  return (scale lc⁻¹ r,scale lc⁻¹ a,scale lc⁻¹ b)

def radicalCertificate (xs : List ℚ) : List ℚ × List ℚ × List ℚ × List ℚ × List ℚ × ℕ := Id.run do
  let f := trim xs
  let g := (euclid f (derivative f)).1
  let s := (divide f g).1
  let bez := euclid s (derivative s)
  -- Multiplicity is at most the degree. The first exact power gives a smaller certificate.
  let mut power := [1]
  for k in [:f.length+1] do
    let (q,r) := divide power f
    if r.isEmpty then return (s,g,q,bez.2.1,bez.2.2,k)
    power := trim (mul power s)
  return (s,g,[],bez.2.1,bez.2.2,0)

/-- Newton identities applied to multiplication by S in the quotient by Q.
The generated characteristic polynomial is certified afterwards by divisibility. -/
def characteristicCandidate (q s : List ℚ) : List ℚ := Id.run do
  let q := trim q
  let d := q.length-1
  let mut t := [1]
  let mut traces : Array ℚ := #[0]
  let mut c : Array ℚ := #[1]
  for j in [:d] do
    let k := j+1
    t := (divide (mul t s) q).2
    let mut tr : ℚ := 0
    for i in [:d] do
      let v := (divide (List.replicate i 0 ++ t) q).2
      tr := tr+(v[i]?).getD 0
    traces := traces.push tr
    let mut a : ℚ := 0
    for i in [:k] do
      a := a + c[k-1-i]! * traces[i+1]!
    c := c.push (-a/k)
  return c.toList.reverse

end SinSum.Coeffs
