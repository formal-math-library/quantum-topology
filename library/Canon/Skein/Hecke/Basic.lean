import Canon.RepresentationTheory.Hecke.TypeA
import Canon.Topology.Knot.Braid
import Mathlib.Analysis.Complex.Circle
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Quotient.Basic


open Set unitInterval

namespace HeckeAlgebra

variable {k : Type*} [Field k] (x : kˣ) (N n : ℕ)

abbrev SlNParam : Type _ := HeckeAlgebra k x⁻¹ ((x : k) ^ N - ((x : k) ^ N)⁻¹) n

noncomputable abbrev generator (i : Fin (n - 1)) : SlNParam x N n := T i

/-- The parameter `q^(1/2N) = e^(2πi / (2N(K+N)))` of the level `K`, for which
`q = e^(2πi / (K+N))`.

See more: andersen-ueno-rt-from-cft p.8
Convention: for `N = 0`, outside the source's `N ≥ 2`, the division by zero makes the exponent `0` and the value `1`; `K = 0` is allowed. -/
noncomputable def andersenUenoParameter (N K : ℕ) : ℂˣ :=
  Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / (2 * N * (K + N))))
    (Complex.exp_ne_zero _)

noncomputable def idempotent (i : Fin (n - 1)) : SlNParam x N n :=
  ((x : k) ^ (2 * N) + 1)⁻¹ •
    ((x : k) ^ (2 * N) • 1 - (x : k) ^ (N + 1) • generator x N n i)






variable {n} in
def wordPerm (w : List (Fin (n - 1))) : Equiv.Perm (Fin n) :=
  (w.map fun i : Fin (n - 1) => Equiv.swap (⟨i, by omega⟩ : Fin n) ⟨i + 1, by omega⟩).prod

variable {n} in
noncomputable def permLength (π : Equiv.Perm (Fin n)) : ℕ :=
  sInf {m | ∃ w : List (Fin (n - 1)), w.length = m ∧ wordPerm w = π}

open Classical in
variable {n} in
noncomputable def reducedWord (π : Equiv.Perm (Fin n)) : List (Fin (n - 1)) :=
  if h : ∃ w : List (Fin (n - 1)), w.length = permLength π ∧ wordPerm w = π then h.choose
  else []

noncomputable def permBraid (π : Equiv.Perm (Fin n)) : SlNParam x N n :=
  ((reducedWord π).map (generator x N n)).prod

def quantumInt (j : ℕ) : k :=
  ∑ i ∈ Finset.range j, ((x ^ ((N : ℤ) * ((j : ℤ) - 1 - 2 * i)) : kˣ) : k)

def quantumFactorial : k := ∏ j ∈ Finset.range n, quantumInt x N (j + 1)

noncomputable def jonesWenzlCoeff (π : Equiv.Perm (Fin n)) : k :=
  (x : k) ^ (N * n.choose 2) / quantumFactorial x N n *
    (-((x ^ (1 - (N : ℤ)) : kˣ) : k)) ^ permLength π

noncomputable def jonesWenzl : SlNParam x N n :=
  ∑ π, jonesWenzlCoeff x N n π • permBraid x N n π

noncomputable def jonesWenzlSym : SlNParam x N n :=
  ∑ π, (((x ^ (-((N * n.choose 2 : ℕ) : ℤ)) : kˣ) : k) / quantumFactorial x N n *
    (x : k) ^ ((N + 1) * permLength π)) • permBraid x N n π

end HeckeAlgebra

namespace Homfly

structure FramedPoints where
  points : Finset ℂ
  norm_lt_one : ∀ p ∈ points, ‖p‖ < 1
  direction : points → Circle
  sign : points → ℤˣ

namespace FramedPoints

instance : Neg FramedPoints := ⟨fun ℓ => { ℓ with sign := fun p => -ℓ.sign p }⟩

noncomputable def empty : FramedPoints :=
  ⟨∅, fun p hp => (Finset.notMem_empty p hp).elim, fun _ => 1, fun _ => 1⟩

end FramedPoints

noncomputable def couponSlot (N j : ℕ) (s : I) : I :=
  projIcc 0 1 zero_le_one ((4 * j + 1 + s) / (4 * N))

structure SpecialRibbonGraph (N : ℕ) (ℓ₀ ℓ₁ : FramedPoints) where
  bands : ℕ
  annuli : ℕ
  coupons : ℕ
  toFun :
    C((Fin bands × I × I) ⊕ (Fin annuli × Circle × I) ⊕ (Fin coupons × I × I), ℂ × ℝ)
  attach : Fin bands × Bool ≃ (ℓ₀.points ⊕ ℓ₁.points) ⊕ Fin coupons × Fin N
  attach_spec : ∀ b e, match attach (b, e) with
    | .inl (.inl p) => (e = false ↔ ℓ₀.sign p = 1) ∧ ∃ w : ℝ, 0 < w ∧ ∀ s : I,
        toFun (.inl (b, if e then 1 else 0, s)) = (p + ((((s : ℝ) - 1 / 2) * w : ℝ) : ℂ) *
          (ℓ₀.direction p : ℂ), 0)
    | .inl (.inr p) => (e = false ↔ ℓ₁.sign p = -1) ∧ ∃ w : ℝ, 0 < w ∧ ∀ s : I,
        toFun (.inl (b, if e then 1 else 0, s)) = (p + ((((s : ℝ) - 1 / 2) * w : ℝ) : ℂ) *
          (ℓ₁.direction p : ℂ), 1)
    | .inr (c, j) => ∀ s : I,
        toFun (.inl (b, if e then 1 else 0, s)) = toFun (.inr (.inr (c, couponSlot N j s, 0)))
  coupon_uniform : ∀ b b' e e' c j j', attach (b, e) = .inr (c, j) →
    attach (b', e') = .inr (c, j') → e = e'
  injOn : InjOn toFun
    {z | ∀ b e s, z = .inl (b, if e then 1 else 0, s) → (attach (b, e)).isLeft}
  mem : ∀ z, ‖(toFun z).1‖ < 1 ∧ ((toFun z).2 ∈ Ioo 0 1 ∨
    ∃ b e s, z = .inl (b, if e then 1 else 0, s) ∧ (attach (b, e)).isLeft)
  tame : (∃ F : C(((Fin bands × I × I) ⊕ (Fin annuli × Circle × I) ⊕
      (Fin coupons × I × I)) × Icc (-1 : ℝ) 1, ℂ × ℝ),
      (∀ z, F (z, ⟨0, by norm_num⟩) = toFun z) ∧ InjOn F
        {y | ∀ b e s, y.1 = .inl (b, if e then 1 else 0, s) → (attach (b, e)).isLeft}) ∧
    (∀ b, ∃ G : C(ℝ × ℝ × ℝ, ℂ × ℝ),
      (∀ t s : I, G (t, s, 0) = toFun (.inl (b, t, s))) ∧
      InjOn G (Icc (-1 / 2) (3 / 2) ×ˢ Icc (-1 / 2) (3 / 2) ×ˢ Icc (-1) 1)) ∧
    (∀ a, ∃ G : C(Circle × ℝ × ℝ, ℂ × ℝ),
      (∀ z (s : I), G (z, s, 0) = toFun (.inr (.inl (a, z, s)))) ∧
      InjOn G (univ ×ˢ Icc (-1 / 2) (3 / 2) ×ˢ Icc (-1) 1)) ∧
    ∀ c, ∃ G : C(ℝ × ℝ × ℝ, ℂ × ℝ),
      (∀ t s : I, G (t, s, 0) = toFun (.inr (.inr (c, t, s)))) ∧
      InjOn G (Icc (-1 / 2) (3 / 2) ×ˢ Icc (-1 / 2) (3 / 2) ×ˢ Icc (-1) 1)

namespace SpecialRibbonGraph

def pieceFlags (f : I × I → ℂ × ℝ) (coupon : Bool) : Set ((I → ℂ × ℝ) × Bool) :=
  {q | ∃ t s : C(I, I), Monotone t ∧ Monotone s ∧ q = (fun u => f (t u, s u), coupon)}

def annulusFlags (f : ℝ × I → ℂ × ℝ) : Set ((I → ℂ × ℝ) × Bool) :=
  {q | ∃ (θ : C(I, ℝ)) (s : C(I, I)), Monotone θ ∧ Monotone s ∧
    q = (fun u => f (θ u, s u), false)}

variable {N : ℕ} {ℓ₀ ℓ₁ ℓ₂ : FramedPoints}

def flags (R : SpecialRibbonGraph N ℓ₀ ℓ₁) : Set ((I → ℂ × ℝ) × Bool) :=
  (⋃ b, pieceFlags (fun p => R.toFun (.inl (b, p))) false) ∪
    (⋃ a, annulusFlags fun p => R.toFun (.inr (.inl (a, Circle.exp p.1, p.2)))) ∪
    ⋃ c, pieceFlags (fun p => R.toFun (.inr (.inr (c, p)))) true

def Isotopic (R R' : SpecialRibbonGraph N ℓ₀ ℓ₁) : Prop :=
  ∃ φ : C(I × (ℂ × ℝ), ℂ × ℝ),
    (∀ t, ∃ e : (ℂ × ℝ) ≃ₜ (ℂ × ℝ), ⇑e = fun p => φ (t, p)) ∧
    (∀ p, φ (0, p) = p) ∧ (∀ t, ∃ R'' : SpecialRibbonGraph N ℓ₀ ℓ₁,
      R''.flags = (fun q => (fun u => φ (t, q.1 u), q.2)) '' R.flags) ∧
    R'.flags = (fun q => (fun u => φ (1, q.1 u), q.2)) '' R.flags

def stdBox : Set (ℂ × ℝ) := {p | |p.1.re| ≤ 1 ∧ |p.1.im| ≤ 1 ∧ |p.2| ≤ 1}

def boxChart (c : ℂ) (h r : ℝ) (p : ℂ × ℝ) : ℂ × ℝ := (c + r * p.1, h + r * p.2)

def IsLocalFamily {ι : Type} (R : ι → SpecialRibbonGraph N ℓ₀ ℓ₁)
    (P : ι → Set ((I → ℂ × ℝ) × Bool)) : Prop :=
  ∃ c h r, 0 < r ∧
    (∀ p ∈ stdBox, ‖(boxChart c h r p).1‖ < 1 ∧ (boxChart c h r p).2 ∈ Ioo 0 1) ∧
    (∀ i j, {q ∈ (R i).flags | ∀ u, q.1 u ∉ boxChart c h r '' interior stdBox} =
      {q ∈ (R j).flags | ∀ u, q.1 u ∉ boxChart c h r '' interior stdBox}) ∧
    ∀ i, {q ∈ (R i).flags | ∀ u, q.1 u ∈ boxChart c h r '' stdBox} =
      (fun q => (boxChart c h r ∘ q.1, q.2)) '' P i

def braidPicture {m : ℕ} (β : GeometricBraid m) (lo hi : ℝ) :
    Set ((I → ℂ × ℝ) × Bool) :=
  ⋃ j, pieceFlags (fun p => ((⟨(4 * (β.strand j p.1).1 + 1 + p.2) / (4 * m) - 1 / 2,
    (β.strand j p.1).2 / m⟩ : ℂ), lo + (hi - lo) * p.1)) false

noncomputable def twistPicture (ε : ℤ) : Set ((I → ℂ × ℝ) × Bool) :=
  pieceFlags (fun p => (-1 / 8 + ((((p.2 : ℝ) - 1 / 2) / 4 : ℝ) : ℂ) *
    Complex.exp (2 * Real.pi * ε * (p.1 : ℝ) * Complex.I), 2 * p.1 - 1)) false

noncomputable def circlePicture : Set ((I → ℂ × ℝ) × Bool) :=
  annulusFlags fun p => ((((1 + p.2) / 4 : ℝ) : ℂ) * Complex.exp (p.1 * Complex.I), 0)

noncomputable def couponCutPicture (N : ℕ) : Set ((I → ℂ × ℝ) × Bool) :=
  pieceFlags (fun p => ((((p.1 : ℝ) - 1 / 2 : ℝ) : ℂ), -1 / 4 + (p.2 : ℝ) / 8)) true ∪
    pieceFlags (fun p => ((((p.1 : ℝ) - 1 / 2 : ℝ) : ℂ), 1 / 4 - (p.2 : ℝ) / 8)) true ∪
    braidPicture (.refl N) (-1) (-1 / 4) ∪ braidPicture (.refl N) (1 / 4) 1

/-- The picture turned half round the horizontal axis through the middle of the box that is
perpendicular to the plane of the picture: `(u + iv, z)` goes to `(-u + iv, -z)`, so bands that
ran up run down. -/
def turnPicture (P : Set ((I → ℂ × ℝ) × Bool)) : Set ((I → ℂ × ℝ) × Bool) :=
  (fun q => (fun u => (-starRingEnd ℂ (q.1 u).1, -(q.1 u).2), q.2)) '' P

open HeckeAlgebra in
/-- The elements that the skein module of the cylinder divides out: the differences of isotopic
graphs and the local relations between graphs that agree outside a box, namely the skein
relation, the two framing relations, the circle relation and the two coupon relations. The second
coupon relation is the first with every picture turned by `turnPicture`, so with the orientations
reversed. A permutation enters a coupon relation as the positive braid of any of its reduced
words.

See more: andersen-ueno-rt-from-cft p.9
See more: andersen-ueno-rt-from-cft p.10
See more: andersen-ueno-rt-from-cft p.9
Convention: `x`, for `q^(1/2N)`, is any unit of a field, `N` any natural; the source has `N ≥ 2`, `andersenUenoParameter N K`. Local changes are made in homothetic copies of `stdBox`. `g_N` is `jonesWenzlCoeff` on positive permutation braids, zero if the quantum factorial is, never at the source's. -/
noncomputable def relations {k : Type*} [Field k] (x : kˣ) (N : ℕ)
    (ℓ₀ ℓ₁ : FramedPoints) :
    Set (SpecialRibbonGraph N ℓ₀ ℓ₁ →₀ k) :=
  {v | ∃ R R', Isotopic R R' ∧ v = .single R 1 - .single R' 1} ∪
  {v | ∃ R : Fin 3 → SpecialRibbonGraph N ℓ₀ ℓ₁, IsLocalFamily R
    ![braidPicture (.generator (n := 2) ⟨0, by decide⟩ true) (-1) 1,
      braidPicture (.generator (n := 2) ⟨0, by decide⟩ false) (-1) 1,
      braidPicture (.refl 2) (-1) 1] ∧ v = (x : k) • .single (R 0) 1 -
        (x : k)⁻¹ • .single (R 1) 1 -
        ((x : k) ^ N - ((x : k) ^ N)⁻¹) • .single (R 2) 1} ∪
  {v | ∃ (R : Fin 2 → SpecialRibbonGraph N ℓ₀ ℓ₁) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧
    IsLocalFamily R ![twistPicture ε, braidPicture (.refl 1) (-1) 1] ∧
    v = .single (R 0) 1 - ((x ^ (ε * ((N : ℤ) ^ 2 - 1)) : kˣ) : k) • .single (R 1) 1} ∪
  {v | ∃ R : Fin 2 → SpecialRibbonGraph N ℓ₀ ℓ₁,
    IsLocalFamily R ![circlePicture, ∅] ∧
    v = .single (R 0) 1 - quantumInt x N N • .single (R 1) 1} ∪
  {v | ∃ (R : Option (Equiv.Perm (Fin N)) → SpecialRibbonGraph N ℓ₀ ℓ₁)
      (w : Equiv.Perm (Fin N) → List (Fin (N - 1))),
    (∀ π, wordPerm (w π) = π ∧ (w π).length = permLength π) ∧
    IsLocalFamily R (fun o => o.elim (couponCutPicture N) fun π => braidPicture
      (GeometricBraid.ofWord (n := N) ((w π).map fun i => (i, true))) (-1) 1) ∧
    v = .single (R none) 1 - ∑ π, jonesWenzlCoeff x N N π • .single (R (some π)) 1} ∪
  {v | ∃ (R : Option (Equiv.Perm (Fin N)) → SpecialRibbonGraph N ℓ₀ ℓ₁)
      (w : Equiv.Perm (Fin N) → List (Fin (N - 1))),
    (∀ π, wordPerm (w π) = π ∧ (w π).length = permLength π) ∧
    IsLocalFamily R (fun o => turnPicture (o.elim (couponCutPicture N) fun π => braidPicture
      (GeometricBraid.ofWord (n := N) ((w π).map fun i => (i, true))) (-1) 1)) ∧
    v = .single (R none) 1 - ∑ π, jonesWenzlCoeff x N N π • .single (R (some π)) 1}

end SpecialRibbonGraph

open SpecialRibbonGraph

variable {k : Type*} [Field k] (x : kˣ) (N : ℕ)

/-- The **skein module** `H(D² × [0,1], ℓ₀, ℓ₁)` of the cylinder: the span of the special ribbon
graphs with bottom `ℓ₀` and top `-ℓ₁`, divided by isotopy and by the local relations.

See more: andersen-ueno-rt-from-cft p.9
See more: andersen-ueno-rt-from-cft p.10
See more: andersen-ueno-rt-from-cft p.9
Convention: the field, the unit `x` standing for `q^(1/2N)` and the natural number `N` are arbitrary; the source's module is the one at `N ≥ 2` and `HeckeAlgebra.andersenUenoParameter N K`. -/
abbrev skeinModule (ℓ₀ ℓ₁ : FramedPoints) : Type _ :=
  (SpecialRibbonGraph N ℓ₀ ℓ₁ →₀ k) ⧸ Submodule.span k (relations x N ℓ₀ ℓ₁)

variable {x N} {ℓ₀ ℓ₁ ℓ₂ : FramedPoints}

variable (x) in
/-- The class of a special ribbon graph in the skein module of the cylinder.

See more: andersen-ueno-rt-from-cft p.9
See more: andersen-ueno-rt-from-cft p.10
See more: andersen-ueno-rt-from-cft p.9 -/
noncomputable def skeinClass (R : SpecialRibbonGraph N ℓ₀ ℓ₁) :
    skeinModule x N ℓ₀ ℓ₁ :=
  Submodule.Quotient.mk (Finsupp.single R 1)

def SpecialRibbonGraph.IsStacking (R₁ : SpecialRibbonGraph N ℓ₀ ℓ₁)
    (R₂ : SpecialRibbonGraph N ℓ₁ ℓ₂) (R : SpecialRibbonGraph N ℓ₀ ℓ₂) : Prop :=
  {q ∈ R.flags | ∀ u, (q.1 u).2 ≤ 1 / 2} =
      (fun q => (fun u => ((q.1 u).1, (q.1 u).2 / 2), q.2)) '' R₁.flags ∧
    {q ∈ R.flags | ∀ u, 1 / 2 ≤ (q.1 u).2} =
      (fun q => (fun u => ((q.1 u).1, (1 + (q.1 u).2) / 2), q.2)) '' R₂.flags

def SpecialRibbonGraph.IsVertical {ℓ : FramedPoints} (R : SpecialRibbonGraph N ℓ ℓ) : Prop :=
  R.annuli = 0 ∧ R.coupons = 0 ∧ ∀ b, ∃ (p : ℓ.points) (w : ℝ), 0 < w ∧ ∀ t s : I,
    R.toFun (.inl (b, t, s)) =
      (p + ((((s : ℝ) - 1 / 2) * w : ℝ) : ℂ) * (ℓ.direction p : ℂ),
      if ℓ.sign p = 1 then (t : ℝ) else 1 - t)

noncomputable def closingMap (p : ℂ × ℝ) : ℂ × ℝ :=
  (((1 / 2 + p.1.re / 4 : ℝ) : ℂ) * Complex.exp (2 * Real.pi * p.2 * Complex.I),
    1 / 2 - p.1.im / 4)

def SpecialRibbonGraph.IsClosure {ℓ : FramedPoints} (R : SpecialRibbonGraph N ℓ ℓ)
    (R' : SpecialRibbonGraph N .empty .empty) : Prop :=
  (fun q => (closingMap ∘ q.1, q.2)) '' R.flags ⊆ R'.flags ∧
    range R'.toFun = closingMap '' range R.toFun

variable (x N) in
structure MarkovTrace (ℓ : FramedPoints) where
  toFun : skeinModule x N ℓ ℓ →ₗ[k] k
  eval : skeinModule x N .empty .empty →ₗ[k] k
  eval_empty : ∀ R : SpecialRibbonGraph N .empty .empty, R.bands = 0 → R.annuli = 0 →
    R.coupons = 0 → eval (skeinClass x R) = 1
  map_closure : ∀ R R', SpecialRibbonGraph.IsClosure R R' →
    toFun (skeinClass x R) = eval (skeinClass x R')

end Homfly
