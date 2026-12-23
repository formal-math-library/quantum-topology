/-
Tests for the integral lattices of the SO(3) theory.
-/
import Canon.WRT.IntegralLattice
import Canon.WRT.BandedPoints.Sanity
import Canon.WRT.IntegralRing.Sanity
import Canon.WRT.TQFT.Witnesses.SphereBracket
import Canon.Lemmas.Checks.PointStateSpace.HandlebodySkeins
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.WRT.ClosedValueIntegral
import Canon.Lemmas.WRT.EtaFive
import Canon.Lemmas.WRT.FramedLinkChange
import Canon.Lemmas.WRT.PointStateSpace.BallModel
import Canon.Lemmas.WRT.PointStateSpace.ConnectedLattice
import Canon.Lemmas.WRT.PointStateSpace.RationalForm
import Canon.Lemmas.WRT.PointStateSpace.SkeinVectorTwo
import Canon.Lemmas.WRT.PointStateSpace.SolidTorusModel
import Canon.Lemmas.WRT.PointStateSpace.TorusGluing

/-!
# Tests for `WRT.PointStateSpace.lattice`, `connectedLattice`, `rationalForm` and
`IsSkeinVectorMap`

* The vector of a 3-manifold without closed component, of any weight, lies in the lattice; on a
  connected surface these are the connected manifolds, on the empty surface the empty ones.
* At `p = 5` and `A = exp (π i / 5)` the vector of the 3-sphere, `η` times that of the empty
  manifold, is in the space over `K` but not in the lattice, `η` being no algebraic integer.
* At an odd prime `p` and a primitive `2p`-th root of unity the space over `K` is a form of the
  complex space, on every surface with points: independence over `K` is independence over `ℂ`.  It
  is the universal construction with the coefficients `K`.
* The lattice of the connected manifolds is the lattice on a connected surface.  On the sphere at
  `p = 5` the pairing with a ball carries it onto exactly `η O_p`, so it misses the ball beside a
  3-sphere, of value `η²`; with two points of colour one it holds the vector of the arch at
  `p = 3`.  Off the connected surfaces it differs from the lattice on the empty surface.
* At `p = 3` and `A = exp (π i / 3)` the vector of the empty manifold is a nonzero element of the
  lattice, half of it is in the space over `K` but not in the lattice, and `i` times it is not
  even in the space over `K`; the same holds on the sphere for the vector of the ball, on
  the torus for that of a solid torus, and on the sphere with two points of colour one for the
  ball with an arch.
* A map carrying skeins to vectors is unique and is the map of `WRT.exists_tqft` to the state space;
  for a piece of the 3-sphere it takes a link to a vector which pairs with a link in the other piece
  to `η` times their Kauffman bracket.  Its kernel is the radical of the pairing.
* At every primitive `2p`-th root such a map of the solid torus has rank `(p - 1) / 2` at least.  At
  `p = 2`, `A ^ 4 = -1` every filling has one, which is not zero for the ball and the solid torus.
  At `p = 3` every filling has one; that of the solid torus is not zero, puts `(2 + z) / (1 - ζ)`
  in the lattice, and is onto where closed manifolds have values.  That every filling has one at
  every odd `p` is a theorem of Blanchet, Habegger, Masbaum and Vogel, not tested here.
* The weight of the filling enters: the empty 3-manifold of weight `n` has a map, with the value
  `κ ^ n` at the empty link, and the zero map is none.
* A map over `ℂ` gives one over every ring with a unit of value `A`; for the empty 3-manifold no
  other variable of the skein module has one.
-/

namespace WRT.IntegralLatticeSanity

open scoped Manifold ContDiff
open BordismB Set PointStateSpace

noncomputable section

variable {p : ℕ} {A : ℂˣ} {S : ExtendedSurface}

/-- Property. The vector of a 3-manifold without closed component, of any weight and with any
tangle, lies in the lattice. -/
theorem mk_mem_lattice {P : BandedPoints S} (F : PointFilling P) (hF : F.NoClosedComponent) :
    PointStateSpace.mk p A F ∈ lattice p A P :=
  Submodule.subset_span ⟨F, hF, rfl⟩

/-- Property. On a connected surface the lattice is spanned by the connected vacuum vectors, as
in GMW's definition, and holds each of them. -/
theorem lattice_connected [ConnectedSpace S.surface.carrier] (P : BandedPoints S) :
    lattice p A P = Submodule.span (integralRing p A)
      {v | ∃ F : PointFilling P,
        ConnectedSpace F.2.1.toBordismB.carrier ∧ PointStateSpace.mk p A F = v} :=
  lattice_eq_span_connected p A P

/-- Value. On the empty surface the lattice is spanned by the vectors of the empty manifolds: a
manifold with a point has a closed component there. -/
theorem lattice_emptySurface [IsEmpty S.surface.carrier] (P : BandedPoints S) :
    lattice p A P = Submodule.span (integralRing p A)
      {v | ∃ F : PointFilling P,
        IsEmpty F.2.1.toBordismB.carrier ∧ PointStateSpace.mk p A F = v} := by
  simp only [lattice, PointFilling.noClosedComponent_iff_isEmpty]

/-- Property. The vector of every 3-manifold, connected or not, lies in the space over `K`. -/
theorem mk_mem_rationalForm {P : BandedPoints S} (F : PointFilling P) :
    PointStateSpace.mk p A F ∈ rationalForm p A P :=
  Submodule.subset_span ⟨F, rfl⟩

/-- Property. The space over `K` is closed under multiplication by `K`, and the lattice by
`O_p`. -/
theorem smul_mem {P : BandedPoints S} {x y : PointStateSpace p A P}
    (hx : x ∈ lattice p A P) (hy : y ∈ rationalForm p A P) :
    (∀ r ∈ integralRing p A, r • x ∈ lattice p A P) ∧
      ∀ r ∈ coefficientField p A, r • y ∈ rationalForm p A P :=
  ⟨fun r hr => Submodule.smul_mem _ (⟨r, hr⟩ : integralRing p A) hx,
    fun r hr => Submodule.smul_mem _ (⟨r, hr⟩ : coefficientField p A) hy⟩

/-- Property. The space over `K` spans the complex space. -/
theorem span_rationalForm (P : BandedPoints S) :
    Submodule.span ℂ (rationalForm p A P : Set (PointStateSpace p A P)) = ⊤ :=
  top_unique (PointStateSpace.span_range_mk (p := p) (A := A) (P := P) ▸
    Submodule.span_mono Submodule.subset_span)

/-- Property. At an odd prime and a primitive `2p`-th root of unity, on every surface with points,
vectors of the space over `K` which are independent over `K` are independent over `ℂ`. -/
theorem linearIndependent_rationalForm (hp : p.Prime) (hp2 : p ≠ 2)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) (P : BandedPoints S) {ι : Type*}
    {v : ι → PointStateSpace p A P} (hv : ∀ i, v i ∈ rationalForm p A P)
    (h : LinearIndependent (coefficientField p A) v) : LinearIndependent ℂ v :=
  have : Fact p.Prime := ⟨hp⟩
  linearIndependent_of_rationalForm hp2 hA hv h

/-- Property. So some basis of the complex space spans the space over `K` over `K`: the space
over `K` is a form of `V_p`, of the same dimension, and `V_p` is it with the scalars extended. -/
theorem exists_basis_spans_rationalForm (hp : p.Prime) (hp2 : p ≠ 2)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) (P : BandedPoints S) :
    ∃ (ι : Type 1) (b : Module.Basis ι ℂ (PointStateSpace p A P)),
      Submodule.span (coefficientField p A) (range b) = rationalForm p A P :=
  have : Fact p.Prime := ⟨hp⟩
  exists_basis_rationalForm hp2 hA

/-- Property. At an odd prime and a primitive `2p`-th root a `K`-linear map `r` from `ℂ` to `K`
applies to the coefficients of vectors: the values which test the combinations lie in `K`. -/
theorem exists_coefficientwise (hp : p.Prime) (hp2 : p ≠ 2) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    (P : BandedPoints S) (r : ℂ →ₗ[coefficientField p A] coefficientField p A) :
    ∃ g : PointStateSpace p A P →+ PointStateSpace p A P (coefficientField p A),
      ∀ (c : ℂ) (F : PointFilling P), g (c • PointStateSpace.mk p A F) =
        r c • PointStateSpace.mk p A F (coefficientField p A) := by
  have : Fact p.Prime := ⟨hp⟩
  let K := coefficientField p A
  let N := pointKernel p A P ⊔ turnbackSpan P
  let N' := pointKernel p A P K ⊔ turnbackSpan P K
  let n : (PointFilling P →₀ ℂ) →+ (PointFilling P →₀ K) :=
    Finsupp.mapRange.addMonoidHom r.toAddMonoidHom
  have hker : ∀ a ∈ pointKernel p A P, n a ∈ pointKernel p A P K := by
    intro a ha
    simp only [pointKernel, Submodule.mem_iInf, LinearMap.mem_ker] at ha ⊢
    intro E' W L z
    have hzK : ∀ F, z.1 F ∈ K := fun F => by
      rcases z.2 F with ⟨X, LX, j₁, j₂, -, -, hv⟩ | ⟨-, h0⟩
      · exact hv.mem_coefficientField hp2 hA
      · rw [h0]
        exact zero_mem _
    have key : ∀ b : PointFilling P →₀ ℂ, Finsupp.linearCombination K z.1 (n b) =
        r (Finsupp.linearCombination ℂ z.1 b) := fun b => by
      induction b using Finsupp.induction_linear with
      | zero => simp
      | add b c hb hc => simp only [map_add, hb, hc, Subfield.coe_add]
      | single F c =>
        have h := congrArg (Subtype.val : K → ℂ) (r.map_smul (⟨z.1 F, hzK F⟩ : K) c)
        rw [show n (Finsupp.single F c) = Finsupp.single F (r c) from
            Finsupp.mapRange_single (hf := r.map_zero),
          Finsupp.linearCombination_single, Finsupp.linearCombination_single, smul_eq_mul,
          mul_comm c]
        exact (mul_comm _ _).trans h.symm
    rw [key, ha E' W L z, map_zero, ZeroMemClass.coe_zero]
  have hturn : ∀ a ∈ turnbackSpan P, n a ∈ turnbackSpan P K := fun a ha => by
    rw [turnbackSpan, Finsupp.mem_supported] at ha ⊢
    exact (Finset.coe_subset.2 (Finsupp.support_mapRange (hf := r.map_zero))).trans ha
  have hle : N.toAddSubgroup ≤ N'.toAddSubgroup.comap n := fun a ha => by
    obtain ⟨b, hb, c, hc, rfl⟩ := Submodule.mem_sup.1 ha
    refine AddSubgroup.mem_comap.2 (show n (b + c) ∈ N' from ?_)
    rw [map_add]
    exact add_mem (Submodule.mem_sup_left (hker b hb)) (Submodule.mem_sup_right (hturn c hc))
  refine ⟨QuotientAddGroup.map N.toAddSubgroup N'.toAddSubgroup n hle, fun c F => ?_⟩
  have h1 : ∀ (R : Type) [CommRing R] [Algebra R ℂ] (d : R), d • PointStateSpace.mk p A F R =
      (Submodule.Quotient.mk (Finsupp.single F d) :
        (PointFilling P →₀ R) ⧸ (pointKernel p A P R ⊔ turnbackSpan P R)) := fun R _ _ d => by
    rw [show Finsupp.single F d = d • Finsupp.single F (1 : R) by simp,
      Submodule.Quotient.mk_smul]
    rfl
  rw [h1, h1]
  exact congrArg Submodule.Quotient.mk (Finsupp.mapRange_single (hf := r.map_zero))

/-- Property. At an odd prime and a primitive `2p`-th root of unity the space over `K` is the
universal construction with the coefficients `K`, on every surface with points: the isomorphism
carries vectors to vectors. -/
theorem exists_linearEquiv_rationalForm (hp : p.Prime) (hp2 : p ≠ 2)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) (P : BandedPoints S) :
    ∃ e : PointStateSpace p A P (coefficientField p A) ≃ₗ[coefficientField p A] rationalForm p A P,
      ∀ F, (e (PointStateSpace.mk p A F (coefficientField p A)) : PointStateSpace p A P) =
        PointStateSpace.mk p A F := by
  let K := coefficientField p A
  obtain ⟨f, hf, hr, -⟩ := BandedPointsSanity.exists_linearMap_complex p A P K
  obtain ⟨r, hr'⟩ := (Algebra.linearMap K ℂ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  obtain ⟨g, hg⟩ := exists_coefficientwise hp hp2 hA P r
  have hgf : Function.LeftInverse g f := fun x => by
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective (pointKernel p A P K ⊔ turnbackSpan P K) x
    induction a using Finsupp.induction_linear with
    | zero => exact (congrArg g (map_zero f)).trans (map_zero g)
    | add a b ha hb =>
      exact (congrArg g (map_add f _ _)).trans ((map_add g _ _).trans (congrArg₂ (· + ·) ha hb))
    | single F c =>
      have h : (Submodule.Quotient.mk (Finsupp.single F c) : PointStateSpace p A P K) =
          c • PointStateSpace.mk p A F K := by
        rw [show Finsupp.single F c = c • Finsupp.single F (1 : K) by simp]
        rfl
      refine (congrArg (fun y => g (f y)) h).trans (Eq.trans ?_ h.symm)
      rw [map_smul, hf]
      exact (hg c F).trans (congrArg (· • PointStateSpace.mk p A F K) (LinearMap.congr_fun hr' c))
  exact ⟨(LinearEquiv.ofInjective f hgf.injective).trans (LinearEquiv.ofEq _ _ hr), hf⟩

/-- Property. The lattice lies in the space over `K`. -/
theorem lattice_subset_rationalForm (P : BandedPoints S) :
    (lattice p A P : Set (PointStateSpace p A P)) ⊆ rationalForm p A P := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨F, -, rfl⟩ := hx; exact mk_mem_rationalForm F
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul r x _ hx =>
    exact Submodule.smul_mem _ (⟨r.1, Subfield.subset_closure r.2⟩ : coefficientField p A) hx

/-! ### The lattice at `p = 5`: closed components are excluded -/

/-- At `p = 5` and `A = exp (π i / 5)` the constant `η` is no algebraic integer. -/
theorem eta_five_not_isIntegral (hA : (A : ℂ) = Complex.exp (Real.pi * Complex.I / 5)) :
    ¬ IsIntegral ℤ (eta 5 A) :=
  WRT.eta_five_not_isIntegral hA

/-- Anti-example. At `p = 5` and `A = exp (π i / 5)` some vector of a manifold with a closed
component is in the space over `K` but not in the lattice: the 3-sphere, of value `η`, while the
empty manifolds have the values `κ ^ n`, algebraic integers. -/
theorem exists_notMem_lattice_five (hA : (A : ℂ) = Complex.exp (Real.pi * Complex.I / 5)) :
    ∃ F : PointFilling (BandedPoints.empty ExtendedSurface.empty),
      ConnectedSpace F.2.1.toBordismB.carrier ∧
      PointStateSpace.mk 5 A F ∈ rationalForm 5 A (BandedPoints.empty ExtendedSurface.empty) ∧
      PointStateSpace.mk 5 A F ∉ lattice 5 A (BandedPoints.empty ExtendedSurface.empty) := by
  classical
  let N := TQFTSanity.emptyManifold 0
  let K : Skein.FramedLink (𝓡∂ (2 + 1)) N.toBordismB.carrier := ∅
  have hK : (BandedPoints.empty ExtendedSurface.empty).IsTangle N.toBordismB.inCollar
      (K : Set N.toBordismB.carrier) :=
    BandedPointsSanity.isTangle_empty_of_framedLink N.reverse K
  have hNe : IsEmpty N.toBordismB.carrier :=
    inferInstanceAs (IsEmpty (emptyBordism (ClosedOrientedManifold.empty 2)
      (ClosedOrientedManifold.empty 2)).carrier)
  let M := extendedSphere 0
  have hM := TQFTSanity.connectedSpace_extendedSphere 0
  let F₀ : PointFilling (BandedPoints.empty ExtendedSurface.empty) :=
    ⟨⟨ExtendedSurface.empty, inferInstance⟩, M,
      ((∅ : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier) : Set M.toBordismB.carrier),
      BandedPointsSanity.isTangle_empty_of_framedLink M ∅⟩
  have hg : F₀.IsGluedValue 5 A N K (eta 5 A) := by
    have hp := (PairSanity.isPairValue_sphere 5 A).overHalfSpace
    rw [Skein.FramedLink.map_empty] at hp
    obtain ⟨X, LX, j₁, j₂, hX, hLX, hv⟩ :=
      IsGluedValue.of_isPairValue_of_isEmpty (M := M) (L := ∅) N hp
    refine ⟨X, LX, j₁, j₂, hX, hLX, ?_⟩
    convert hv using 1
    show eta 5 A = kappa 5 A ^ ((0 : ℤ) + 0) * eta 5 A
    rw [add_zero, zpow_zero, one_mul]
  let z : PointFilling (BandedPoints.empty ExtendedSurface.empty) → ℂ := fun G =>
    if G = F₀ then eta 5 A else if h : ∃ v, G.IsGluedValue 5 A N K v then h.choose else 0
  obtain ⟨φ, hφ⟩ := BandedPointsSanity.exists_linearMap_apply_mk 5 A N
    (K : Set N.toBordismB.carrier) hK z
    (fun G => by
      by_cases hG : G = F₀
      · subst hG
        exact Or.inl (by simpa only [z, if_pos] using hg)
      · by_cases h : ∃ v, G.IsGluedValue 5 A N K v
        · exact Or.inl (by simpa only [z, if_neg hG, dif_pos h] using h.choose_spec)
        · exact Or.inr ⟨h, by simp only [z, if_neg hG, dif_neg h]⟩)
    fun G hG => absurd hG (BandedPointsSanity.not_hasTurnback_empty G)
  have hκ : ∀ m : ℤ, IsIntegral ℤ (kappa 5 A ^ m) := fun m => by
    have h20 : kappa 5 A ^ 20 = 1 := by
      rw [TQFTSanity.kappa_five_exp A hA, ← Complex.exp_nat_mul,
        show ((20 : ℕ) : ℂ) * -(Real.pi * Complex.I / 10) =
          ((-1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_int_mul_two_pi_mul_I]
    refine IsIntegral.of_pow (n := 20) (by norm_num) ?_
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, h20, one_zpow]
    exact isIntegral_one
  refine ⟨F₀, hM, mk_mem_rationalForm F₀, fun hmem => eta_five_not_isIntegral hA ?_⟩
  have hlat : ∀ x ∈ lattice 5 A (BandedPoints.empty ExtendedSurface.empty),
      IsIntegral ℤ (φ x) := fun x hx => by
    rw [lattice_emptySurface] at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨G, hG, rfl⟩ := hx
      rw [hφ]
      have hne : G ≠ F₀ := fun e => by
        subst e
        exact hG.false hM.toNonempty.some
      by_cases h : ∃ v, G.IsGluedValue 5 A N K v
      · simp only [z, if_neg hne, dif_pos h]
        obtain ⟨X, LX, j₁, j₂, hX, -, hv⟩ := h.choose_spec
        have := TQFTSanity.isEmpty_of_isGluing hX
        rw [(TQFTSanity.isExtendedValue_iff_of_isEmpty X LX _).1 hv]
        exact hκ _
      · simp only [z, if_neg hne, dif_neg h]
        exact isIntegral_zero
    | zero => rw [map_zero]; exact isIntegral_zero
    | add x y _ _ hx hy => rw [map_add]; exact hx.add hy
    | smul r x _ hx =>
      rw [show r • x = (r : ℂ) • x from rfl, map_smul]
      exact (IntegralRingSanity.isIntegral_of_mem 5 A r.2).mul hx
  have := hlat _ hmem
  rwa [hφ, show z F₀ = eta 5 A from if_pos rfl] at this

/-! ### The lattice of the connected manifolds -/

/-- Property. The vector of every connected 3-manifold with boundary the surface, of any weight
and with any tangle, lies in the lattice of the connected manifolds. -/
theorem mk_mem_connectedLattice {P : BandedPoints S} (F : PointFilling P)
    (hF : ConnectedSpace F.2.1.toBordismB.carrier) :
    PointStateSpace.mk p A F ∈ connectedLattice p A P :=
  Submodule.subset_span ⟨F, hF, rfl⟩

/-- Property. On a connected surface the lattice of the connected manifolds is the lattice. -/
theorem connectedLattice_eq_lattice [ConnectedSpace S.surface.carrier] (P : BandedPoints S) :
    connectedLattice p A P = lattice p A P :=
  (lattice_eq_span_connected p A P).symm

/-- Anti-example. On the empty surface the two lattices differ at `p = 5`: the vector of the
3-sphere is in that of the connected manifolds only. -/
theorem connectedLattice_ne_lattice_five (hA : (A : ℂ) = Complex.exp (Real.pi * Complex.I / 5)) :
    connectedLattice 5 A (BandedPoints.empty ExtendedSurface.empty) ≠
      lattice 5 A (BandedPoints.empty ExtendedSurface.empty) := by
  obtain ⟨F, hF, -, hnot⟩ := exists_notMem_lattice_five hA
  exact fun h => hnot (h ▸ mk_mem_connectedLattice F hF)

/-- Anti-example. At `p = 5` the vector of two 3-spheres, of value `η²`, is in the space over `K`
but not in the lattice of the connected manifolds, whose values are multiples of `η`. -/
theorem exists_notMem_connectedLattice_five
    (hA : (A : ℂ) = Complex.exp (Real.pi * Complex.I / 5)) :
    ∃ (S' : ExtendedSurface) (F : PointFilling (BandedPoints.empty S')),
      PointStateSpace.mk 5 A F ∈ rationalForm 5 A (BandedPoints.empty S') ∧
      PointStateSpace.mk 5 A F ∉ connectedLattice 5 A (BandedPoints.empty S') := by
  classical
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hA' : IsPrimitiveRoot (A : ℂ) (2 * 5) := by
    rw [hA, show (Real.pi * Complex.I / 5 : ℂ) =
      2 * Real.pi * Complex.I / ((2 * 5 : ℕ) : ℂ) by push_cast; ring]
    exact Complex.isPrimitiveRoot_exp _ (by norm_num)
  have hκ : kappa 5 A ≠ 0 := by
    rw [TQFTSanity.kappa_five_exp A hA]
    exact Complex.exp_ne_zero _
  have hη : eta 5 A ≠ 0 := fun h => eta_five_not_isIntegral hA (h ▸ isIntegral_zero)
  have h0 : ∀ {E E' F F' : ExtendedSurface} (X : ExtendedBordismB E E')
      (X' : ExtendedBordismB F F'),
      ((∅ : Skein.FramedLink (𝓡∂ (2 + 1)) (X.sum X').toBordismB.carrier) :
        Set (X.sum X').toBordismB.carrier) =
      Sum.inl '' ((∅ : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier) :
        Set X.toBordismB.carrier) ∪
      Sum.inr '' ((∅ : Skein.FramedLink (𝓡∂ (2 + 1)) X'.toBordismB.carrier) :
        Set X'.toBordismB.carrier) := by
    intro E E' F F' X X'
    have h1 : ((∅ : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier) :
        Set X.toBordismB.carrier) = ∅ := Skein.FramedLink.coe_empty
    have h2 : ((∅ : Skein.FramedLink (𝓡∂ (2 + 1)) X'.toBordismB.carrier) :
        Set X'.toBordismB.carrier) = ∅ := Skein.FramedLink.coe_empty
    rw [h1, h2, Set.image_empty, Set.image_empty, Set.union_empty]
    exact Skein.FramedLink.coe_empty (M := (X.sum X').toBordismB.carrier)
  have he : IsEmpty (TQFTSanity.emptyManifold 0).toBordismB.carrier :=
    inferInstanceAs (IsEmpty (emptyBordism (ClosedOrientedManifold.empty 2)
      (ClosedOrientedManifold.empty 2)).carrier)
  let M := (extendedSphere 0).sum (extendedSphere 0)
  let N := (TQFTSanity.emptyManifold 0).sum (TQFTSanity.emptyManifold 0)
  have hN₀ : IsEmpty N.toBordismB.carrier :=
    inferInstanceAs (IsEmpty ((TQFTSanity.emptyManifold 0).toBordismB.carrier ⊕
      (TQFTSanity.emptyManifold 0).toBordismB.carrier))
  have hM : IsExtendedValue 5 A M ∅ (eta 5 A * eta 5 A) := by
    have h1 : IsExtendedValue 5 A (extendedSphere 0) ∅ (eta 5 A) := by
      simpa using TQFTSanity.isExtendedValue_extendedSphere 5 A 0
    exact TQFTSanity.isExtendedValue_sum _ _ ∅ ∅ ∅ (h0 _ _) h1 h1 hκ
  have hN : IsExtendedValue 5 A N ∅ (1 * 1) := by
    have h1 : IsExtendedValue 5 A (TQFTSanity.emptyManifold 0) ∅ 1 :=
      (TQFTSanity.isExtendedValue_iff_of_isEmpty _ ∅ _).2 (zpow_zero _).symm
    exact TQFTSanity.isExtendedValue_sum _ _ ∅ ∅ ∅ (h0 _ _) h1 h1 hκ
  let S' := ExtendedSurface.empty.sum ExtendedSurface.empty
  have hS : IsEmpty S'.surface.carrier := Function.isEmpty N.toBordismB.outEnd
  let K : Skein.FramedLink (𝓡∂ (2 + 1)) N.toBordismB.carrier := ∅
  have hK : (BandedPoints.empty S').IsTangle N.toBordismB.inCollar
      (K : Set N.toBordismB.carrier) :=
    BandedPointsSanity.isTangle_empty_of_framedLink N.reverse K
  let F₀ : PointFilling (BandedPoints.empty S') :=
    ⟨⟨S', hS⟩, M,
      ((∅ : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier) : Set M.toBordismB.carrier),
      BandedPointsSanity.isTangle_empty_of_framedLink M ∅⟩
  have hg : F₀.IsGluedValue 5 A N K (eta 5 A * eta 5 A) := by
    obtain ⟨X, LX, j₁, j₂, hX, hLX, hv⟩ := IsGluedValue.of_isExtendedValue hM hN hκ
    refine ⟨X, LX, j₁, j₂, hX, hLX, ?_⟩
    simpa using hv
  let z : PointFilling (BandedPoints.empty S') → ℂ := fun G =>
    if G = F₀ then eta 5 A * eta 5 A
    else if h : ∃ v, G.IsGluedValue 5 A N K v then h.choose else 0
  obtain ⟨φ, hφ⟩ := BandedPointsSanity.exists_linearMap_apply_mk 5 A N
    (K : Set N.toBordismB.carrier) hK z
    (fun G => by
      by_cases hG : G = F₀
      · subst hG
        exact Or.inl (by simpa only [z, if_pos] using hg)
      · by_cases h : ∃ v, G.IsGluedValue 5 A N K v
        · exact Or.inl (by simpa only [z, if_neg hG, dif_pos h] using h.choose_spec)
        · exact Or.inr ⟨h, by simp only [z, if_neg hG, dif_neg h]⟩)
    fun G hG => absurd hG (BandedPointsSanity.not_hasTurnback_empty G)
  have hne : ¬ ConnectedSpace M.toBordismB.carrier := fun h => by
    have : ConnectedSpace ((extendedSphere 0).toBordismB.carrier ⊕
        (extendedSphere 0).toBordismB.carrier) := h
    obtain ⟨a⟩ := (TQFTSanity.connectedSpace_extendedSphere 0).toNonempty
    rcases isClopen_iff.1 (⟨isClosed_range_inl, isOpen_range_inl⟩ : IsClopen (range
        (Sum.inl : (extendedSphere 0).toBordismB.carrier →
          (extendedSphere 0).toBordismB.carrier ⊕
            (extendedSphere 0).toBordismB.carrier))) with h | h
    · exact Set.notMem_empty _ (h ▸ mem_range_self a)
    · obtain ⟨b, hb⟩ := h.symm ▸ mem_univ (Sum.inr a)
      exact Sum.inl_ne_inr hb
  have hlat : ∀ x ∈ connectedLattice 5 A (BandedPoints.empty S'),
      ∃ y ∈ integralRing 5 A, φ x = eta 5 A * y := fun x hx => by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨G, hG, rfl⟩ := hx
      have hGne : G ≠ F₀ := fun e => hne (by subst e; exact hG)
      rw [hφ]
      by_cases h : ∃ v, G.IsGluedValue 5 A N K v
      · simp only [z, if_neg hGne, dif_pos h]
        obtain ⟨X, LX, j₁, j₂, hX, -, hv⟩ := h.choose_spec
        have hB := hX.toBordism_isGluing
        have hX' : ConnectedSpace X.toBordismB.carrier :=
          Function.Surjective.connectedSpace (fun x => by
            rcases (hB.range_union ▸ mem_univ x : x ∈ range j₁ ∪ range j₂) with ⟨w, rfl⟩ | ⟨w, -⟩
            · exact ⟨w, rfl⟩
            · exact hN₀.elim w) hB.continuous_left
        exact KirbyColour.exists_eq_eta_mul_of_isExtendedValue hA' (by norm_num)
          (IntegralRingSanity.coe_mem 5 A (by decide) hA')
          (fun h => IntegralRingSanity.I_mem 5 A h) hX' hv
      · simp only [z, if_neg hGne, dif_neg h]
        exact ⟨0, zero_mem _, (mul_zero _).symm⟩
    | zero => exact ⟨0, zero_mem _, by rw [map_zero, mul_zero]⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha, hxa⟩ := hx
      obtain ⟨b, hb, hyb⟩ := hy
      exact ⟨a + b, add_mem ha hb, by rw [map_add, hxa, hyb, mul_add]⟩
    | smul r x _ hx =>
      obtain ⟨a, ha, hxa⟩ := hx
      exact ⟨r * a, mul_mem r.2 ha, by
        rw [show r • x = (r : ℂ) • x from rfl, map_smul, hxa, smul_eq_mul]; ring⟩
  refine ⟨S', F₀, mk_mem_rationalForm F₀, fun hmem => eta_five_not_isIntegral hA ?_⟩
  obtain ⟨y, hy, he⟩ := hlat _ hmem
  rw [hφ, show z F₀ = eta 5 A * eta 5 A from if_pos rfl] at he
  rw [mul_left_cancel₀ hη he]
  exact IntegralRingSanity.isIntegral_of_mem 5 A hy

/-- The model of the 3-ball glues with another ball to the 3-sphere of weight `0`. -/
theorem exists_ball_gluing :
    ∃ (H : ExtendedBordismB ExtendedSurface.empty SpherePoints.sphereSurface)
      (ι : EuclideanSpace ℝ (Fin 2) × ℝ → H.toBordismB.carrier),
      IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) ∞ ι ∧ Function.Injective ι ∧
      (Skein.thickenedOrientation (Manifold.Orientation.euclidean 2)).Preserves
        H.toBordismB.orientation ι ∧
      range ι = ((𝓡∂ (2 + 1)).boundary H.toBordismB.carrier)ᶜ ∧
      ∃ (N : ExtendedBordismB SpherePoints.sphereSurface ExtendedSurface.empty)
        (j₁ : H.toBordismB.carrier → (extendedSphere 0).toBordismB.carrier)
        (j₂ : N.toBordismB.carrier → (extendedSphere 0).toBordismB.carrier),
        H.IsGluing N (extendedSphere 0) j₁ j₂ := by
  obtain ⟨H, ι, h₁, h₂, h₃, h₄, hw, N₀, j₁, j₂, hG₀⟩ := SpherePoints.exists_ballModel
  refine ⟨H, ι, h₁, h₂, h₃, h₄, ⟨N₀, 0⟩, j₁, j₂, ?_⟩
  have hsub : Subsingleton (AlgebraicTopology.singularCohomologyB ℝ
      SpherePoints.sphereSurface.surface.carrier ℝ 1) :=
    AlgebraicTopology.subsingleton_singularCohomology_one_sphere ℝ ℝ le_rfl
  obtain ⟨β, hβ, -⟩ := SpherePoints.sphereSurface.isLagrangian
  refine ⟨hG₀, β, hβ, ?_⟩
  rw [Subsingleton.elim (BordismB.pullLagrangian _ _) (BordismB.pushLagrangian _ _),
    LinearMap.BilinForm.maslovIndex_self_outer β hβ.isAlt]
  simp [hw]

/-- If a gluing of `H` and `N` is connected, so is every gluing of `N` with a connected
3-manifold: every component of `N` meets the middle surface. -/
theorem connectedSpace_of_isGluing {E E' T U U' : ExtendedSurface}
    {H : ExtendedBordismB E T} {N : ExtendedBordismB T U} {X : ExtendedBordismB E U}
    {j : H.toBordismB.carrier → X.toBordismB.carrier}
    {i : N.toBordismB.carrier → X.toBordismB.carrier} (h : H.IsGluing N X j i)
    [ConnectedSpace X.toBordismB.carrier] [Nonempty H.toBordismB.carrier]
    {W : ExtendedBordismB E' T} [ConnectedSpace W.toBordismB.carrier]
    {Y : ExtendedBordismB E' U'} {k : W.toBordismB.carrier → Y.toBordismB.carrier}
    {l : N.toBordismB.carrier → Y.toBordismB.carrier}
    (hk : Continuous k) (hl : Continuous l) (hcov : range k ∪ range l = univ)
    (hseam : ∀ w v, (∃ y : T.surface.carrier,
      w = W.toBordismB.outCollar (Manifold.halfLineMk 0, y) ∧
        v = N.toBordismB.inCollar (Manifold.halfLineMk 0, y)) → k w = l v) :
    ConnectedSpace Y.toBordismB.carrier := by
  have hB := h.toBordism_isGluing
  obtain ⟨w₀⟩ := (inferInstance : Nonempty W.toBordismB.carrier)
  refine connectedSpace_iff_connectedComponent.2 ⟨k w₀, eq_univ_of_forall fun x => ?_⟩
  by_contra hx
  obtain ⟨U, hU, hkU, hxU⟩ : ∃ U : Set Y.toBordismB.carrier, IsClopen U ∧ k w₀ ∈ U ∧ x ∉ U := by
    rw [connectedComponent_eq_iInter_isClopen] at hx
    simp only [mem_iInter, not_forall] at hx
    obtain ⟨⟨U, hU, hw⟩, hxU⟩ := hx
    exact ⟨U, hU, hw, hxU⟩
  have hrange : range k ⊆ U :=
    (isPreconnected_range hk).subset_isClopen hU ⟨k w₀, mem_range_self _, hkU⟩
  obtain ⟨v, rfl⟩ : x ∈ range l :=
    (hcov ▸ mem_univ x : x ∈ range k ∪ range l).resolve_left fun h' => hxU (hrange h')
  let V : Set N.toBordismB.carrier := l ⁻¹' Uᶜ
  have hV : IsClopen V := hU.compl.preimage hl
  have hclosed : IsClosed (i '' V) := (hV.1.isCompact.image hB.continuous_right).isClosed
  have hne : ∀ w, ∀ v ∈ V, j w ≠ i v := fun w v hv he => by
    obtain ⟨y, -, hy⟩ := (hB.eq_iff w v).1 he
    exact hv (hrange ⟨_, hseam _ v ⟨y, rfl, hy⟩⟩)
  have hcompl : (i '' V)ᶜ = range j ∪ i '' Vᶜ := by
    ext z
    constructor
    · intro hz
      rcases (hB.range_union ▸ mem_univ z : z ∈ range j ∪ range i) with hj | ⟨v, rfl⟩
      · exact Or.inl hj
      · exact Or.inr ⟨v, fun hv => hz (mem_image_of_mem i hv), rfl⟩
    · rintro (⟨w, rfl⟩ | ⟨v, hv, rfl⟩) ⟨v', hv', he⟩
      · exact hne w v' hv' he.symm
      · exact hv (hB.injective_right he ▸ hv')
  have hopen : IsOpen (i '' V) := by
    rw [← isClosed_compl_iff, hcompl]
    exact (isCompact_range hB.continuous_left).isClosed.union
      (hV.2.isClosed_compl.isCompact.image hB.continuous_right).isClosed
  rcases isClopen_iff.1 ⟨hclosed, hopen⟩ with he | he
  · exact notMem_empty _ (he ▸ mem_image_of_mem i (show v ∈ V from hxU))
  · obtain ⟨w⟩ := (inferInstance : Nonempty H.toBordismB.carrier)
    obtain ⟨v', hv', hv''⟩ := he.symm ▸ mem_univ (j w)
    exact hne w v' hv' hv''.symm

/-- Value on a connected surface. At `p = 5` and `A = exp (π i / 5)` take the sphere and the
pairing with a ball: it is `η` on the vector of a ball, and it carries the lattice of the
connected manifolds onto exactly `η O_p`; the ball beside a 3-sphere pairs to `η²`, so its vector
lies in the space over `K` and in neither lattice. -/
theorem connectedLattice_sphere_five
    (hA : (A : ℂ) = Complex.exp (Real.pi * Complex.I / 5)) :
    ∃ (S' : ExtendedSurface) (φ : PointStateSpace 5 A (BandedPoints.empty S') →ₗ[ℂ] ℂ)
      (F G : PointFilling (BandedPoints.empty S')),
      ConnectedSpace S'.surface.carrier ∧
      Nonempty (S'.surface.carrier ≃ₜ SpherePoints.sphereSurface.surface.carrier) ∧
      ConnectedSpace F.2.1.toBordismB.carrier ∧
      φ (PointStateSpace.mk 5 A F) = eta 5 A ∧
      φ '' connectedLattice 5 A (BandedPoints.empty S') =
        (fun r => eta 5 A * r) '' integralRing 5 A ∧
      φ (PointStateSpace.mk 5 A G) = eta 5 A * eta 5 A ∧
      PointStateSpace.mk 5 A G ∈ rationalForm 5 A (BandedPoints.empty S') ∧
      PointStateSpace.mk 5 A G ∉ connectedLattice 5 A (BandedPoints.empty S') ∧
      PointStateSpace.mk 5 A G ∉ lattice 5 A (BandedPoints.empty S') := by
  classical
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hA' : IsPrimitiveRoot (A : ℂ) (2 * 5) := by
    rw [hA, show (Real.pi * Complex.I / 5 : ℂ) =
      2 * Real.pi * Complex.I / ((2 * 5 : ℕ) : ℂ) by push_cast; ring]
    exact Complex.isPrimitiveRoot_exp _ (by norm_num)
  have hκ : kappa 5 A ≠ 0 := by
    rw [TQFTSanity.kappa_five_exp A hA]
    exact Complex.exp_ne_zero _
  have hη : eta 5 A ≠ 0 := fun h => eta_five_not_isIntegral hA (h ▸ isIntegral_zero)
  obtain ⟨H, ι, h₁, -, -, h₄, N, j₁, j₂, hG⟩ := exists_ball_gluing
  let E₀ := TQFTSanity.emptyManifold 0
  let M := extendedSphere 0
  let S' := SpherePoints.sphereSurface.sum ExtendedSurface.empty
  have hS₂ : ConnectedSpace SpherePoints.sphereSurface.surface.carrier :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere (x := 0) (r := 1) (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) zero_le_one)
  have hsub₁ : Subsingleton (AlgebraicTopology.singularCohomologyB ℝ
      SpherePoints.sphereSurface.surface.carrier ℝ 1) :=
    AlgebraicTopology.subsingleton_singularCohomology_one_sphere ℝ ℝ le_rfl
  have hsub₂ : Subsingleton (AlgebraicTopology.singularCohomologyB ℝ
      ExtendedSurface.empty.surface.carrier ℝ 1) :=
    BordismB.subsingleton_singularCohomology_one_of_isEmpty ExtendedSurface.empty.surface
  have hEe : IsEmpty E₀.toBordismB.carrier :=
    inferInstanceAs (IsEmpty (emptyBordism (ClosedOrientedManifold.empty 2)
      (ClosedOrientedManifold.empty 2)).carrier)
  have hHc : ConnectedSpace H.toBordismB.carrier := by
    have hd : closure (range ι) = univ := by
      rw [h₄, ModelWithCorners.compl_boundary]
      exact ((𝓡∂ (2 + 1)).dense_interior (M := H.toBordismB.carrier)).closure_eq
    exact connectedSpace_iff_univ.2 ⟨⟨ι 0, trivial⟩,
      hd ▸ (isPreconnected_range h₁.contMDiff.continuous).closure⟩
  obtain ⟨X₀, i₁, i₂, hX₀⟩ := ExtendedBordismB.exists_isGluing E₀ E₀
  have hX₀e : IsEmpty X₀.toBordismB.carrier := TQFTSanity.isEmpty_of_isGluing hX₀
  have hE : IsExtendedValue 5 A E₀ ∅ 1 :=
    (TQFTSanity.isExtendedValue_iff_of_isEmpty _ ∅ _).2 (zpow_zero _).symm
  have hv₀ : IsExtendedValue 5 A X₀ ∅ 1 := by
    refine (TQFTSanity.isExtendedValue_iff_of_isEmpty X₀ ∅ _).2 ?_
    rw [hX₀.weight_eq_add_of_isEmpty]
    exact (zpow_zero _).symm
  have hvM : IsExtendedValue 5 A M ∅ (eta 5 A) := by
    simpa using TQFTSanity.isExtendedValue_extendedSphere 5 A 0
  obtain ⟨X₁, LX₁, k₁, k₂, hX₁, hLX₁, hv₁⟩ := IsGluedValue.of_isExtendedValue hvM hE hκ
  obtain rfl : LX₁ = ∅ := (Skein.FramedLink.eq_empty_iff _).2 (by
    simpa [Skein.FramedLink.coe_empty] using hLX₁)
  have hsum₀ := hG.sum hX₀
  have hsum₁ := hG.sum hX₁
  let N' := N.sum E₀
  have hempty : ∀ {E E' F F' : ExtendedSurface} (X : ExtendedBordismB E E')
      (X' : ExtendedBordismB F F'),
      ((∅ : Skein.FramedLink (𝓡∂ (2 + 1)) (X.sum X').toBordismB.carrier) :
        Set (X.sum X').toBordismB.carrier) =
      Sum.inl '' ((∅ : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier) :
        Set X.toBordismB.carrier) ∪
      Sum.inr '' ((∅ : Skein.FramedLink (𝓡∂ (2 + 1)) X'.toBordismB.carrier) :
        Set X'.toBordismB.carrier) := fun X X' => by
    rw [Skein.FramedLink.coe_empty (M := X.toBordismB.carrier),
      Skein.FramedLink.coe_empty (M := X'.toBordismB.carrier), Set.image_empty, Set.image_empty,
      Set.union_empty]
    exact Skein.FramedLink.coe_empty (M := (X.sum X').toBordismB.carrier)
  have hlink : ∀ {E E' F F' U U' : ExtendedSurface} (W : ExtendedBordismB E E')
      (W' : ExtendedBordismB F F') (Y : ExtendedBordismB U U')
      (f : W.toBordismB.carrier → Y.toBordismB.carrier)
      (g : W'.toBordismB.carrier → Y.toBordismB.carrier),
      ((∅ : Skein.FramedLink (𝓡∂ (2 + 1)) Y.toBordismB.carrier) : Set Y.toBordismB.carrier) =
        f '' ((∅ : Skein.FramedLink (𝓡∂ (2 + 1)) W.toBordismB.carrier) : Set W.toBordismB.carrier) ∪
        g '' ((∅ : Skein.FramedLink (𝓡∂ (2 + 1)) W'.toBordismB.carrier) :
          Set W'.toBordismB.carrier) := fun W W' Y f g => by
    rw [Skein.FramedLink.coe_empty (M := W.toBordismB.carrier),
      Skein.FramedLink.coe_empty (M := W'.toBordismB.carrier), Set.image_empty, Set.image_empty,
      Set.union_empty]
    exact Skein.FramedLink.coe_empty (M := Y.toBordismB.carrier)
  let F : PointFilling (BandedPoints.empty S') :=
    ⟨⟨ExtendedSurface.empty.sum ExtendedSurface.empty, inferInstance⟩, H.sum E₀,
      ((∅ : Skein.FramedLink (𝓡∂ (2 + 1)) (H.sum E₀).toBordismB.carrier) :
        Set (H.sum E₀).toBordismB.carrier),
      BandedPointsSanity.isTangle_empty_of_framedLink _ _⟩
  let G : PointFilling (BandedPoints.empty S') :=
    ⟨⟨ExtendedSurface.empty.sum ExtendedSurface.empty, inferInstance⟩, H.sum M,
      ((∅ : Skein.FramedLink (𝓡∂ (2 + 1)) (H.sum M).toBordismB.carrier) :
        Set (H.sum M).toBordismB.carrier),
      BandedPointsSanity.isTangle_empty_of_framedLink _ _⟩
  let K : Skein.FramedLink (𝓡∂ (2 + 1)) N'.toBordismB.carrier := ∅
  have hK : (BandedPoints.empty S').IsTangle N'.toBordismB.inCollar
      (K : Set N'.toBordismB.carrier) :=
    BandedPointsSanity.isTangle_empty_of_framedLink N'.reverse K
  have hcF : ConnectedSpace F.2.1.toBordismB.carrier :=
    Function.Surjective.connectedSpace (f := (Sum.inl : H.toBordismB.carrier →
        H.toBordismB.carrier ⊕ E₀.toBordismB.carrier))
      (by rintro (a | a); exacts [⟨a, rfl⟩, isEmptyElim a]) continuous_inl
  have hcS : ConnectedSpace S'.surface.carrier :=
    Function.Surjective.connectedSpace
      (f := (Sum.inl : SpherePoints.sphereSurface.surface.carrier →
        SpherePoints.sphereSurface.surface.carrier ⊕ ExtendedSurface.empty.surface.carrier))
      (by rintro (a | a); exacts [⟨a, rfl⟩, isEmptyElim a]) continuous_inl
  have hcX : ConnectedSpace ((extendedSphere 0).sum X₀).toBordismB.carrier :=
    have := TQFTSanity.connectedSpace_extendedSphere 0
    Function.Surjective.connectedSpace (f := (Sum.inl : (extendedSphere 0).toBordismB.carrier →
        (extendedSphere 0).toBordismB.carrier ⊕ X₀.toBordismB.carrier))
      (by rintro (a | a); exacts [⟨a, rfl⟩, isEmptyElim a]) continuous_inl
  have hgF : F.IsGluedValue 5 A N' K (eta 5 A) := by
    have h := TQFTSanity.isExtendedValue_sum (extendedSphere 0) X₀ ∅ ∅ ∅
      (hempty _ _) hvM hv₀ hκ
    rw [mul_one] at h
    exact ⟨_, ∅, _, _, hsum₀, hlink _ _ _ _ _, h⟩
  have hgG : G.IsGluedValue 5 A N' K (eta 5 A * eta 5 A) := by
    rw [mul_one] at hv₁
    exact ⟨_, ∅, _, _, hsum₁, hlink _ _ _ _ _,
      TQFTSanity.isExtendedValue_sum (extendedSphere 0) X₁ ∅ ∅ ∅
        (hempty _ _) hvM hv₁ hκ⟩
  have hGc : ¬ ConnectedSpace G.2.1.toBordismB.carrier := fun h => by
    have : ConnectedSpace (H.toBordismB.carrier ⊕ M.toBordismB.carrier) := h
    obtain ⟨b⟩ := (TQFTSanity.connectedSpace_extendedSphere 0).toNonempty
    rcases isClopen_iff.1 (⟨isClosed_range_inl, isOpen_range_inl⟩ : IsClopen (range
        (Sum.inl : H.toBordismB.carrier → H.toBordismB.carrier ⊕ M.toBordismB.carrier))) with h | h
    · exact Set.notMem_empty _ (h ▸ mem_range_self (ι 0))
    · obtain ⟨a, ha⟩ := h.symm ▸ mem_univ (Sum.inr b)
      exact Sum.inl_ne_inr ha
  have hne : F ≠ G := fun h => hGc (h ▸ hcF)
  let z : PointFilling (BandedPoints.empty S') → ℂ := fun W =>
    if W = F then eta 5 A else if W = G then eta 5 A * eta 5 A
    else if h : ∃ v, W.IsGluedValue 5 A N' K v then h.choose else 0
  obtain ⟨φ, hφ⟩ := BandedPointsSanity.exists_linearMap_apply_mk 5 A N'
    (K : Set N'.toBordismB.carrier) hK z
    (fun W => by
      by_cases hF : W = F
      · subst hF; exact Or.inl (by simpa only [z, if_pos] using hgF)
      by_cases hW : W = G
      · subst hW; exact Or.inl (by simpa only [z, if_neg hne.symm, if_pos] using hgG)
      by_cases h : ∃ v, W.IsGluedValue 5 A N' K v
      · exact Or.inl (by simpa only [z, if_neg hF, if_neg hW, dif_pos h] using h.choose_spec)
      · exact Or.inr ⟨h, by simp only [z, if_neg hF, if_neg hW, dif_neg h]⟩)
    fun W hW => absurd hW (BandedPointsSanity.not_hasTurnback_empty W)
  have hφF : φ (PointStateSpace.mk 5 A F) = eta 5 A := (hφ F).trans (by simp only [z, if_pos])
  have hφG : φ (PointStateSpace.mk 5 A G) = eta 5 A * eta 5 A :=
    (hφ G).trans (by simp only [z, if_neg hne.symm, if_pos])
  have hlat : ∀ x ∈ connectedLattice 5 A (BandedPoints.empty S'),
      ∃ y ∈ integralRing 5 A, φ x = eta 5 A * y := fun x hx => by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨W, hW, rfl⟩ := hx
      by_cases hWF : W = F
      · exact ⟨1, one_mem _, by rw [hWF, hφF, mul_one]⟩
      have hWG : W ≠ G := fun e => hGc (e ▸ hW)
      rw [hφ]
      by_cases h : ∃ v, W.IsGluedValue 5 A N' K v
      · simp only [z, if_neg hWF, if_neg hWG, dif_pos h]
        obtain ⟨X, LX, l₁, l₂, hX, -, hv⟩ := h.choose_spec
        have hB := hX.toBordism_isGluing
        have : Nonempty (H.sum E₀).toBordismB.carrier := hcF.toNonempty
        have hXc : ConnectedSpace X.toBordismB.carrier :=
          connectedSpace_of_isGluing hsum₀ hB.continuous_left hB.continuous_right
            hB.range_union fun w v' hwv => (hB.eq_iff w v').2 hwv
        exact KirbyColour.exists_eq_eta_mul_of_isExtendedValue hA' (by norm_num)
          (IntegralRingSanity.coe_mem 5 A (by decide) hA')
          (fun h => IntegralRingSanity.I_mem 5 A h) hXc hv
      · simp only [z, if_neg hWF, if_neg hWG, dif_neg h]
        exact ⟨0, zero_mem _, (mul_zero _).symm⟩
    | zero => exact ⟨0, zero_mem _, by rw [map_zero, mul_zero]⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha, hxa⟩ := hx
      obtain ⟨b, hb, hyb⟩ := hy
      exact ⟨a + b, add_mem ha hb, by rw [map_add, hxa, hyb, mul_add]⟩
    | smul r x _ hx =>
      obtain ⟨a, ha, hxa⟩ := hx
      exact ⟨r * a, mul_mem r.2 ha, by
        rw [show r • x = (r : ℂ) • x from rfl, map_smul, hxa, smul_eq_mul]; ring⟩
  have hnot : PointStateSpace.mk 5 A G ∉ connectedLattice 5 A (BandedPoints.empty S') :=
    fun hmem => eta_five_not_isIntegral hA <| by
      obtain ⟨y, hy, he⟩ := hlat _ hmem
      rw [hφG] at he
      rw [mul_left_cancel₀ hη he]
      exact IntegralRingSanity.isIntegral_of_mem 5 A hy
  refine ⟨S', φ, F, G, hcS, ⟨?_⟩, hcF, hφF, ?_, hφG, mk_mem_rationalForm G, hnot, ?_⟩
  · exact Homeomorph.sumEmpty _ _
  · ext w
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨y, hy, he⟩ := hlat x hx
      exact ⟨y, hy, he.symm⟩
    · rintro ⟨r, hr, rfl⟩
      refine ⟨(⟨r, hr⟩ : integralRing 5 A) • PointStateSpace.mk 5 A F,
        Submodule.smul_mem _ _ (mk_mem_connectedLattice F hcF), ?_⟩
      show φ ((r : ℂ) • PointStateSpace.mk 5 A F) = eta 5 A * r
      rw [map_smul, hφF, smul_eq_mul, mul_comm]
  · rw [← connectedLattice_eq_lattice]
    exact hnot

/-! ### The lattice at `p = 3` -/

/-- At `p = 3` and `A = exp (π i / 3)` there is a linear functional with values `0` and `1` on
the vectors of the 3-manifolds, the pairing with the empty 3-manifold, and `1` on the vector of
the empty one. -/
theorem exists_functional_three (hA : (A : ℂ) = Complex.exp (Real.pi * Complex.I / 3)) :
    ∃ (φ : PointStateSpace 3 A (BandedPoints.empty ExtendedSurface.empty) →ₗ[ℂ] ℂ)
      (F : PointFilling (BandedPoints.empty ExtendedSurface.empty)),
      IsEmpty F.2.1.toBordismB.carrier ∧ φ (PointStateSpace.mk 3 A F) = 1 ∧
        ∀ G, φ (PointStateSpace.mk 3 A G) = 0 ∨ φ (PointStateSpace.mk 3 A G) = 1 := by
  classical
  let N := TQFTSanity.emptyManifold 0
  let K : Skein.FramedLink (𝓡∂ (2 + 1)) N.toBordismB.carrier := ∅
  have hK : (BandedPoints.empty ExtendedSurface.empty).IsTangle N.toBordismB.inCollar
      (K : Set N.toBordismB.carrier) :=
    BandedPointsSanity.isTangle_empty_of_framedLink N.reverse K
  have hone : ∀ (G : PointFilling (BandedPoints.empty ExtendedSurface.empty)) (v : ℂ),
      G.IsGluedValue 3 A N K v → v = 1 := fun G v => by
    rintro ⟨X, LX, j₁, j₂, -, -, hv⟩
    exact TQFTSanity.eq_one_of_isExtendedValue_three_link A hA hv
  let z : PointFilling (BandedPoints.empty ExtendedSurface.empty) → ℂ := fun G =>
    if ∃ v, G.IsGluedValue 3 A N K v then 1 else 0
  obtain ⟨φ, hφ⟩ := BandedPointsSanity.exists_linearMap_apply_mk 3 A N
    (K : Set N.toBordismB.carrier) hK z
    (fun G => by
      by_cases h : ∃ v, G.IsGluedValue 3 A N K v
      · obtain ⟨v, hv⟩ := h
        left
        simp only [z, if_pos (⟨v, hv⟩ : ∃ v, G.IsGluedValue 3 A N K v)]
        exact hone G v hv ▸ hv
      · exact Or.inr ⟨h, if_neg h⟩)
    fun G hG => absurd hG (BandedPointsSanity.not_hasTurnback_empty G)
  have hNe : IsEmpty N.toBordismB.carrier :=
    inferInstanceAs (IsEmpty (emptyBordism (ClosedOrientedManifold.empty 2)
      (ClosedOrientedManifold.empty 2)).carrier)
  refine ⟨φ, ⟨⟨ExtendedSurface.empty, inferInstance⟩, N, (K : Set N.toBordismB.carrier),
    BandedPointsSanity.isTangle_empty_of_framedLink N K⟩, hNe, ?_, fun G => ?_⟩
  · refine (hφ _).trans (if_pos ?_)
    obtain ⟨X, j₁, j₂, hX⟩ := ExtendedBordismB.exists_isGluing N N
    have := TQFTSanity.isEmpty_of_isGluing hX
    exact ⟨_, X, ∅, j₁, j₂, hX, Set.ext fun x => (this.false x).elim,
      (TQFTSanity.isExtendedValue_iff_of_isEmpty X ∅ _).2 rfl⟩
  · rw [hφ G]
    by_cases h : ∃ v, G.IsGluedValue 3 A N K v
    · exact Or.inr (if_pos h)
    · exact Or.inl (if_neg h)

/-- A functional with values `0` and `1` on the vectors of the 3-manifolds takes values in `O_p`
on the lattice. -/
theorem apply_mem_integralRing {P : BandedPoints S} (φ : PointStateSpace p A P →ₗ[ℂ] ℂ)
    (h01 : ∀ G, φ (PointStateSpace.mk p A G) = 0 ∨ φ (PointStateSpace.mk p A G) = 1) :
    ∀ x ∈ lattice p A P, φ x ∈ integralRing p A := fun x hx => by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨G, -, rfl⟩ := hx
    rcases h01 G with h | h <;> rw [h]
    exacts [zero_mem _, one_mem _]
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx =>
    rw [show r • x = (r : ℂ) • x from rfl, map_smul]
    exact mul_mem r.2 hx

/-- Such a functional takes values in `K` on the space over `K`. -/
theorem apply_mem_coefficientField {P : BandedPoints S} (φ : PointStateSpace p A P →ₗ[ℂ] ℂ)
    (h01 : ∀ G, φ (PointStateSpace.mk p A G) = 0 ∨ φ (PointStateSpace.mk p A G) = 1) :
    ∀ x ∈ rationalForm p A P, φ x ∈ coefficientField p A := fun x hx => by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨G, rfl⟩ := hx
    rcases h01 G with h | h <;> rw [h]
    exacts [zero_mem _, one_mem _]
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx =>
    rw [show r • x = (r : ℂ) • x from rfl, map_smul]
    exact mul_mem r.2 hx

/-- Example and anti-example. At `p = 3` and `A = exp (π i / 3)` some vector `v` of the lattice
is not zero, `v / 2` is in the space over `K` but not in the lattice, and `i v` is not in the
space over `K`: the lattice is a module over `ℤ[ζ]` and the space one over `ℚ(ζ)`. -/
theorem lattice_three (hA : (A : ℂ) = Complex.exp (Real.pi * Complex.I / 3)) :
    ∃ v ∈ lattice 3 A (BandedPoints.empty ExtendedSurface.empty), v ≠ 0 ∧
      (1 / 2 : ℂ) • v ∈ rationalForm 3 A (BandedPoints.empty ExtendedSurface.empty) ∧
      (1 / 2 : ℂ) • v ∉ lattice 3 A (BandedPoints.empty ExtendedSurface.empty) ∧
      Complex.I • v ∉ rationalForm 3 A (BandedPoints.empty ExtendedSurface.empty) := by
  obtain ⟨φ, F, hF, hone, h01⟩ := exists_functional_three hA
  have hlat := apply_mem_integralRing φ h01
  have hrat := apply_mem_coefficientField φ h01
  refine ⟨PointStateSpace.mk 3 A F,
    mk_mem_lattice F ((PointFilling.noClosedComponent_iff_isEmpty F).2 hF),
    fun h => one_ne_zero (α := ℂ) ?_, ?_, fun h => ?_, fun h => ?_⟩
  · rw [← hone, h, map_zero]
  · exact (smul_mem (zero_mem _) (mk_mem_rationalForm F)).2 _
      (IntegralRingSanity.half_mem_coefficientField 3 A)
  · have := hlat _ h
    rw [map_smul, hone, smul_eq_mul, mul_one] at this
    exact IntegralRingSanity.half_not_mem 3 A this
  · have := hrat _ h
    rw [map_smul, hone, smul_eq_mul, mul_one] at this
    exact IntegralRingSanity.I_not_mem_coefficientField_three A hA this

/-- Example and anti-example on a surface with points. At `p = 3` and `A = exp (π i / 3)` the
vector `v` of the ball in the space of the sphere is a nonzero element of the lattice, `v / 2` is
in the space over `K` but not in the lattice, and `i v` is not in the space over `K`. -/
theorem lattice_three_sphere (hA : (A : ℂ) = Complex.exp (Real.pi * Complex.I / 3)) :
    ∃ v ∈ lattice 3 A (BandedPoints.empty SpherePoints.sphereSurface), v ≠ 0 ∧
      (1 / 2 : ℂ) • v ∈ rationalForm 3 A (BandedPoints.empty SpherePoints.sphereSurface) ∧
      (1 / 2 : ℂ) • v ∉ lattice 3 A (BandedPoints.empty SpherePoints.sphereSurface) ∧
      Complex.I • v ∉ rationalForm 3 A (BandedPoints.empty SpherePoints.sphereSurface) := by
  classical
  obtain ⟨H, ι, h₁, -, -, h₄, N, j₁, j₂, hG⟩ := exists_ball_gluing
  let K : Skein.FramedLink (𝓡∂ (2 + 1)) N.toBordismB.carrier := ∅
  have hK : (BandedPoints.empty SpherePoints.sphereSurface).IsTangle N.toBordismB.inCollar
      (K : Set N.toBordismB.carrier) :=
    BandedPointsSanity.isTangle_empty_of_framedLink N.reverse K
  let F : PointFilling (BandedPoints.empty SpherePoints.sphereSurface) :=
    ⟨⟨ExtendedSurface.empty, inferInstance⟩, H,
      ((∅ : Skein.FramedLink (𝓡∂ (2 + 1)) H.toBordismB.carrier) : Set H.toBordismB.carrier),
      BandedPointsSanity.isTangle_empty_of_framedLink H ∅⟩
  let z : PointFilling (BandedPoints.empty SpherePoints.sphereSurface) → ℂ := fun G =>
    if ∃ v, G.IsGluedValue 3 A N K v then 1 else 0
  obtain ⟨φ, hφ⟩ := BandedPointsSanity.exists_linearMap_apply_mk 3 A N
    (K : Set N.toBordismB.carrier) hK z
    (fun G => by
      by_cases h : ∃ v, G.IsGluedValue 3 A N K v
      · obtain ⟨v, hv⟩ := h
        left
        simp only [z, if_pos (⟨v, hv⟩ : ∃ v, G.IsGluedValue 3 A N K v)]
        obtain ⟨X, LX, i₁, i₂, -, -, hval⟩ := id hv
        exact TQFTSanity.eq_one_of_isExtendedValue_three_link A hA hval ▸ hv
      · exact Or.inr ⟨h, if_neg h⟩)
    fun G hG => absurd hG (BandedPointsSanity.not_hasTurnback_empty G)
  have h01 : ∀ G, φ (PointStateSpace.mk 3 A G) = 0 ∨ φ (PointStateSpace.mk 3 A G) = 1 := fun G => by
    rw [hφ G]
    by_cases h : ∃ v, G.IsGluedValue 3 A N K v
    · exact Or.inr (if_pos h)
    · exact Or.inl (if_neg h)
  have hone : φ (PointStateSpace.mk 3 A F) = 1 := by
    refine (hφ F).trans (if_pos ⟨_, extendedSphere 0, ∅, j₁, j₂, hG, ?_,
      TQFTSanity.isExtendedValue_extendedSphere 3 A 0⟩)
    simp [F, K, Skein.FramedLink.coe_empty]
  have hF : F.NoClosedComponent := by
    have : ConnectedSpace SpherePoints.sphereSurface.surface.carrier :=
      isConnected_iff_connectedSpace.1 (isConnected_sphere (x := 0) (r := 1) (by
        rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) zero_le_one)
    refine (PointFilling.noClosedComponent_iff_connectedSpace F).2 ?_
    have hd : closure (range ι) = univ := by
      rw [h₄, ModelWithCorners.compl_boundary]
      exact ((𝓡∂ (2 + 1)).dense_interior (M := H.toBordismB.carrier)).closure_eq
    exact connectedSpace_iff_univ.2 ⟨⟨ι 0, trivial⟩,
      hd ▸ (isPreconnected_range h₁.contMDiff.continuous).closure⟩
  refine ⟨PointStateSpace.mk 3 A F, mk_mem_lattice F hF,
    fun h => one_ne_zero (α := ℂ) ?_, ?_, fun h => ?_, fun h => ?_⟩
  · rw [← hone, h, map_zero]
  · exact (smul_mem (zero_mem _) (mk_mem_rationalForm F)).2 _
      (IntegralRingSanity.half_mem_coefficientField 3 A)
  · have := apply_mem_integralRing φ h01 _ h
    rw [map_smul, hone, smul_eq_mul, mul_one] at this
    exact IntegralRingSanity.half_not_mem 3 A this
  · have := apply_mem_coefficientField φ h01 _ h
    rw [map_smul, hone, smul_eq_mul, mul_one] at this
    exact IntegralRingSanity.I_not_mem_coefficientField_three A hA this

/-- Example at genus one. At `p = 3` and `A = exp (π i / 3)` the vector `v` of a solid torus in
the space of the torus is a nonzero element of the lattice, `v / 2` is in the space over `K` but
not in the lattice, and `i v` is not in the space over `K`. -/
theorem lattice_three_torus (hA : (A : ℂ) = Complex.exp (Real.pi * Complex.I / 3)) :
    ∃ v ∈ lattice 3 A (BandedPoints.empty flatTorusExtended), v ≠ 0 ∧
      (1 / 2 : ℂ) • v ∈ rationalForm 3 A (BandedPoints.empty flatTorusExtended) ∧
      (1 / 2 : ℂ) • v ∉ lattice 3 A (BandedPoints.empty flatTorusExtended) ∧
      Complex.I • v ∉ rationalForm 3 A (BandedPoints.empty flatTorusExtended) := by
  obtain ⟨F, φ, hc, hone, h01⟩ := BandedPointsSanity.exists_torus_functional_three A hA
  have : ConnectedSpace flatTorusExtended.surface.carrier :=
    inferInstanceAs (ConnectedSpace (UnitAddTorus (Fin 2)))
  refine ⟨PointStateSpace.mk 3 A F,
    mk_mem_lattice F ((PointFilling.noClosedComponent_iff_connectedSpace F).2 hc),
    fun h => one_ne_zero (α := ℂ) ?_, ?_, fun h => ?_, fun h => ?_⟩
  · rw [← hone, h, map_zero]
  · exact (smul_mem (zero_mem _) (mk_mem_rationalForm F)).2 _
      (IntegralRingSanity.half_mem_coefficientField 3 A)
  · have := apply_mem_integralRing φ h01 _ h
    rw [map_smul, hone, smul_eq_mul, mul_one] at this
    exact IntegralRingSanity.half_not_mem 3 A this
  · have := apply_mem_coefficientField φ h01 _ h
    rw [map_smul, hone, smul_eq_mul, mul_one] at this
    exact IntegralRingSanity.I_not_mem_coefficientField_three A hA this

/-- Example with coloured points. At `p = 3` and `A = exp (π i / 3)`, on the sphere with two
banded points of colour one, the vector `v` of the ball with an arch between the points is a
nonzero element of the lattice, `v / 2` is in the space over `K` but not in the lattice, and
`i v` is not in the space over `K`: the value of the unknot that two arches make is `1`. -/
theorem lattice_three_twoPoints (hA : (A : ℂ) = Complex.exp (Real.pi * Complex.I / 3)) :
    ∃ P : BandedPoints SpherePoints.sphereSurface, P.count = 2 ∧ (∀ i, P.colour i = 1) ∧
      ∃ v ∈ lattice 3 A P, v ≠ 0 ∧ (1 / 2 : ℂ) • v ∈ rationalForm 3 A P ∧
        (1 / 2 : ℂ) • v ∉ lattice 3 A P ∧ Complex.I • v ∉ rationalForm 3 A P := by
  classical
  obtain ⟨H, ι, h₁, -, -, h₄, N, j₁, j₂, hG⟩ := exists_ball_gluing
  obtain ⟨γ, -, g1, g2, g3⟩ :=
    SurfaceArc.exists_arc (F := SpherePoints.sphereSurface.surface.carrier) (SpherePoints.arc 0 0)
  obtain ⟨P, hc, hcol, hT⟩ := BandedPointsSanity.exists_twoPoints_tangle γ g1 g2 g3
  let K : Set N.toBordismB.carrier := CollarArch.arch N.reverse.toBordismB γ
  have hK : P.IsTangle N.toBordismB.inCollar K := hT N.reverse
  let F : PointFilling P := ⟨⟨ExtendedSurface.empty, inferInstance⟩, H, _, hT H⟩
  let z : PointFilling P → ℂ := fun G => if ∃ v, G.IsGluedValue 3 A N K v then 1 else 0
  obtain ⟨φ, hφ⟩ := BandedPointsSanity.exists_linearMap_apply_mk 3 A N K hK z
    (fun G => by
      by_cases h : ∃ v, G.IsGluedValue 3 A N K v
      · obtain ⟨v, hv⟩ := h
        left
        simp only [z, if_pos (⟨v, hv⟩ : ∃ v, G.IsGluedValue 3 A N K v)]
        obtain ⟨X, LX, i₁, i₂, -, -, hval⟩ := id hv
        exact TQFTSanity.eq_one_of_isExtendedValue_three_link A hA hval ▸ hv
      · exact Or.inr ⟨h, if_neg h⟩)
    fun G hG => by
      obtain ⟨i, hi⟩ := BandedPointsSanity.exists_two_le_colour hG
      rw [hcol i] at hi
      omega
  have h01 : ∀ G, φ (PointStateSpace.mk 3 A G) = 0 ∨ φ (PointStateSpace.mk 3 A G) = 1 := fun G => by
    rw [hφ G]
    by_cases h : ∃ v, G.IsGluedValue 3 A N K v
    · exact Or.inr (if_pos h)
    · exact Or.inl (if_neg h)
  have hone : φ (PointStateSpace.mk 3 A F) = 1 := by
    obtain ⟨LX, hLX⟩ := BandedPoints.IsTangle.exists_framedLink_union hG.1 (hT H) hK
    obtain ⟨v, hv⟩ := BandedPointsSanity.exists_isExtendedValue_extendedSphere 3 A 0 LX
    exact (hφ F).trans (if_pos ⟨v, extendedSphere 0, LX, j₁, j₂, hG, hLX, hv⟩)
  have hF : F.NoClosedComponent := by
    have : ConnectedSpace SpherePoints.sphereSurface.surface.carrier :=
      isConnected_iff_connectedSpace.1 (isConnected_sphere (x := 0) (r := 1) (by
        rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) zero_le_one)
    refine (PointFilling.noClosedComponent_iff_connectedSpace F).2 ?_
    have hd : closure (range ι) = univ := by
      rw [h₄, ModelWithCorners.compl_boundary]
      exact ((𝓡∂ (2 + 1)).dense_interior (M := H.toBordismB.carrier)).closure_eq
    exact connectedSpace_iff_univ.2 ⟨⟨ι 0, trivial⟩,
      hd ▸ (isPreconnected_range h₁.contMDiff.continuous).closure⟩
  refine ⟨P, hc, hcol, PointStateSpace.mk 3 A F, mk_mem_lattice F hF,
    fun h => one_ne_zero (α := ℂ) ?_, ?_, fun h => ?_, fun h => ?_⟩
  · rw [← hone, h, map_zero]
  · exact (smul_mem (zero_mem _) (mk_mem_rationalForm F)).2 _
      (IntegralRingSanity.half_mem_coefficientField 3 A)
  · have := apply_mem_integralRing φ h01 _ h
    rw [map_smul, hone, smul_eq_mul, mul_one] at this
    exact IntegralRingSanity.half_not_mem 3 A this
  · have := apply_mem_coefficientField φ h01 _ h
    rw [map_smul, hone, smul_eq_mul, mul_one] at this
    exact IntegralRingSanity.I_not_mem_coefficientField_three A hA this

/-- Example on a connected surface with coloured points. The vector of the ball with the arch lies
in the lattice of the connected manifolds, and half of it does not: the manifolds carry tangles,
and the scalars are integral. -/
theorem connectedLattice_three_twoPoints
    (hA : (A : ℂ) = Complex.exp (Real.pi * Complex.I / 3)) :
    ∃ P : BandedPoints SpherePoints.sphereSurface, P.count = 2 ∧ (∀ i, P.colour i = 1) ∧
      ∃ v ∈ connectedLattice 3 A P, v ≠ 0 ∧ (1 / 2 : ℂ) • v ∉ connectedLattice 3 A P := by
  have : ConnectedSpace SpherePoints.sphereSurface.surface.carrier :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere (x := 0) (r := 1) (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) zero_le_one)
  obtain ⟨P, hc, hcol, v, hv, hv0, -, hhalf, -⟩ := lattice_three_twoPoints hA
  refine ⟨P, hc, hcol, v, ?_, hv0, ?_⟩ <;> rwa [connectedLattice_eq_lattice]

/-! ### Skeins to vectors -/

variable {E : ExtendedSurface} [IsEmpty E.surface.carrier]

/-- Link with the state space of `WRT.StateSpace`, which is `V_p` of the surface without points: a
map carries skeins to vectors when it sends the class of each link to the vector of the 3-manifold
with this link there. -/
theorem exists_isSkeinVectorMap_iff :
    ∃ e : StateSpace p A S ≃ₗ[ℂ] PointStateSpace p A (BandedPoints.empty S),
      ∀ (E : ExtendedSurface) [IsEmpty E.surface.carrier] (H : ExtendedBordismB E S)
        (Φ : Skein.SkeinModule H.toBordismB.orientation ℂ A →ₗ[ℂ]
          PointStateSpace p A (BandedPoints.empty S)),
        IsSkeinVectorMap H Φ ↔
          ∀ L, Φ (Skein.SkeinModule.mk H.toBordismB.orientation ℂ A L) =
            e (StateSpace.mk p A H L) := by
  obtain ⟨e, he⟩ := BandedPointsSanity.exists_linearEquiv_stateSpace p A S
  refine ⟨e, fun E _ H Φ => ⟨fun h L => ?_, fun h => ⟨rfl, fun L hL => (h L).trans (he E H L hL)⟩⟩⟩
  have hL := BandedPointsSanity.isTangle_empty_of_framedLink H L
  exact (h.2 L hL).trans (he E H L hL).symm

/-- Property. Every link of the 3-manifold has a vector, so the map is unique. -/
theorem isSkeinVectorMap_unique {H : ExtendedBordismB E S}
    {Φ Ψ : Skein.SkeinModule H.toBordismB.orientation ℂ A →ₗ[ℂ]
      PointStateSpace p A (BandedPoints.empty S)}
    (hΦ : IsSkeinVectorMap H Φ) (hΨ : IsSkeinVectorMap H Ψ) : Φ = Ψ := by
  obtain ⟨e, he⟩ := exists_isSkeinVectorMap_iff (p := p) (A := A) (S := S)
  exact Skein.SkeinModule.hom_ext _ ℂ A fun L =>
    ((he E H Φ).1 hΦ L).trans ((he E H Ψ).1 hΨ L).symm

/-- Property. Where the skeins of the 3-manifold `H` map onto the state space, each link to its
vector, there is a map carrying skeins to vectors and it is onto, so `V_p` is a quotient of `K(H)`.
For every handlebody `H` the theorem `WRT.exists_tqft` gives such a map `f`. -/
theorem exists_surjective_isSkeinVectorMap {H : ExtendedBordismB E S}
    {f : Skein.SkeinModule H.toBordismB.orientation ℂ A →ₗ[ℂ] StateSpace p A S}
    (hf : Function.Surjective f)
    (hfL : ∀ L, f (Skein.SkeinModule.mk H.toBordismB.orientation ℂ A L) = StateSpace.mk p A H L) :
    ∃ Φ : Skein.SkeinModule H.toBordismB.orientation ℂ A →ₗ[ℂ]
      PointStateSpace p A (BandedPoints.empty S), IsSkeinVectorMap H Φ ∧ Function.Surjective Φ := by
  obtain ⟨e, he⟩ := exists_isSkeinVectorMap_iff (p := p) (A := A) (S := S)
  exact ⟨e.toLinearMap.comp f, (he E H _).2 fun L => congrArg e (hfL L), e.surjective.comp hf⟩

/-- **The bracket.** Let `H` and `N` be two pieces of the 3-sphere. For every link `K` in `N` some
functional, with a value of `θ_p` on the gluing with `N` and `K` at each vector, takes the vector of
every link of `H` to `η` times the Kauffman bracket of its union with `K`: skeins with the same
vector are equal as maps of outsides. -/
theorem exists_functional_bracket {H : ExtendedBordismB ExtendedSurface.empty S}
    {N : ExtendedBordismB S ExtendedSurface.empty}
    {j₁ : H.toBordismB.carrier → (BordismB.sphere 2).carrier}
    {j₂ : N.toBordismB.carrier → (BordismB.sphere 2).carrier}
    (hG : H.IsGluing N ⟨BordismB.sphere 2, 0⟩ j₁ j₂) :
    ∃ e : Skein.SkeinModule (Manifold.sphereOrientation 3) ℂ A ≃ₗ[ℂ] ℂ,
      e (Skein.SkeinModule.mk _ ℂ A ∅) = 1 ∧
      ∀ K : Skein.FramedLink (𝓡∂ (2 + 1)) N.toBordismB.carrier,
        ∃ ψ : PointStateSpace p A (BandedPoints.empty S) →ₗ[ℂ] ℂ,
          (∀ F : PointFilling (BandedPoints.empty S), (∃ v, F.IsGluedValue p A N K v) →
            F.IsGluedValue p A N K (ψ (mk p A F))) ∧
          ∀ Φ : Skein.SkeinModule H.toBordismB.orientation ℂ A →ₗ[ℂ]
              PointStateSpace p A (BandedPoints.empty S), IsSkeinVectorMap H Φ →
            ∀ (L : Skein.FramedLink (𝓡∂ (2 + 1)) H.toBordismB.carrier)
              (Λ : Skein.FramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
            CGP.UnitBall.s3Diffeo '' (Λ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) =
              j₁ '' (L : Set H.toBordismB.carrier) ∪ j₂ '' (K : Set N.toBordismB.carrier) →
            ψ (Φ (Skein.SkeinModule.mk H.toBordismB.orientation ℂ A L)) =
              eta p A * e (Skein.SkeinModule.mk _ ℂ A Λ) := by
  classical
  obtain ⟨e, he0, he⟩ := exists_isPairValue_skein p A
  refine ⟨e, he0, fun K => ?_⟩
  have hK := BandedPointsSanity.isTangle_empty_of_framedLink N.reverse K
  -- the values on the gluings with the links of `H`
  let G : Skein.FramedLink (𝓡∂ (2 + 1)) H.toBordismB.carrier →
      PointFilling (BandedPoints.empty S) := fun L =>
    ⟨⟨ExtendedSurface.empty, inferInstance⟩, H, L,
      BandedPointsSanity.isTangle_empty_of_framedLink H L⟩
  let Q : PointFilling (BandedPoints.empty S) → ℂ → Prop := fun F v =>
    ∃ (L : Skein.FramedLink (𝓡∂ (2 + 1)) H.toBordismB.carrier)
      (Λ : Skein.FramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)), F = G L ∧
      CGP.UnitBall.s3Diffeo '' (Λ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) =
        j₁ '' (L : Set H.toBordismB.carrier) ∪ j₂ '' (K : Set N.toBordismB.carrier) ∧
      v = eta p A * e (Skein.SkeinModule.mk _ ℂ A Λ)
  have hQ : ∀ F v, Q F v → F.IsGluedValue p A N K v := by
    rintro _ _ ⟨L, Λ, rfl, hΛ, rfl⟩
    obtain ⟨X, hX, hv⟩ := BandedPointsSanity.isExtendedValue_sphere_of_isPairValue (he Λ)
    exact ⟨⟨BordismB.sphere 2, 0⟩, X, j₁, j₂, hG, hX.trans hΛ, hv⟩
  let z : PointFilling (BandedPoints.empty S) → ℂ := fun F =>
    if h : ∃ v, Q F v then h.choose else
      if h : ∃ v, F.IsGluedValue p A N K v then h.choose else 0
  have hz : ∀ F : PointFilling (BandedPoints.empty S), (∃ v, F.IsGluedValue p A N K v) →
      F.IsGluedValue p A N K (z F) := fun F h' => by
    by_cases h : ∃ v, Q F v
    · simp only [z, dif_pos h]
      exact hQ F _ h.choose_spec
    · simp only [z, dif_neg h, dif_pos h']
      exact h'.choose_spec
  obtain ⟨ψ, hψ⟩ := BandedPointsSanity.exists_linearMap_apply_mk p A N K hK z
    (fun F => by
      by_cases h : ∃ v, F.IsGluedValue p A N K v
      · exact Or.inl (hz F h)
      · have h' : ¬ ∃ v, Q F v := fun ⟨v, hv⟩ => h ⟨v, hQ F v hv⟩
        exact Or.inr ⟨h, by simp only [z, dif_neg h, dif_neg h']⟩)
    fun F hF => absurd hF (BandedPointsSanity.not_hasTurnback_empty F)
  refine ⟨ψ, fun F hF => hψ F ▸ hz F hF, fun Φ hΦ L Λ hΛ => ?_⟩
  have h : ∃ v, Q (G L) v := ⟨_, L, Λ, rfl, hΛ, rfl⟩
  rw [hΦ.2 L (BandedPointsSanity.isTangle_empty_of_framedLink H L)]
  refine (hψ (G L)).trans ?_
  simp only [z, dif_pos h]
  obtain ⟨L', Λ', hL', hΛ', hv⟩ := h.choose_spec
  have h1 : (L : Set H.toBordismB.carrier) = L' := congrArg Subtype.val
    (eq_of_heq (Sigma.mk.inj_iff.1 (eq_of_heq (Sigma.mk.inj_iff.1 hL').2)).2)
  have h2 : Λ' = Λ := SetLike.coe_injective
    (CGP.UnitBall.s3Diffeo.injective.image_injective (hΛ'.trans (h1 ▸ hΛ.symm)))
  rw [hv, h2]

/-- Anti-example. For a piece of the 3-sphere the zero map is none, where `η` is not zero: the
empty link has a vector of value `η`. -/
theorem not_isSkeinVectorMap_zero_of_isGluing (hη : eta p A ≠ 0)
    {H : ExtendedBordismB ExtendedSurface.empty S} {N : ExtendedBordismB S ExtendedSurface.empty}
    {j₁ : H.toBordismB.carrier → (BordismB.sphere 2).carrier}
    {j₂ : N.toBordismB.carrier → (BordismB.sphere 2).carrier}
    (hG : H.IsGluing N ⟨BordismB.sphere 2, 0⟩ j₁ j₂) :
    ¬ IsSkeinVectorMap H (0 : Skein.SkeinModule H.toBordismB.orientation ℂ A →ₗ[ℂ]
      PointStateSpace p A (BandedPoints.empty S)) := fun h => by
  obtain ⟨e, he, hK⟩ := exists_functional_bracket (p := p) (A := A) hG
  obtain ⟨ψ, -, hψ⟩ := hK ∅
  have h1 := hψ 0 h ∅ ∅ (by simp [Skein.FramedLink.coe_empty])
  rw [LinearMap.zero_apply, map_zero, he, mul_one] at h1
  exact hη h1.symm

/-- **The rank at genus one.** At every primitive `2p`-th root of unity a solid torus of the
3-sphere has `(p - 1) / 2` framed links with independent images under every map that carries skeins
to vectors. -/
theorem exists_linearIndependent_apply_torus (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) :
    ∃ (H : ExtendedBordismB ExtendedSurface.empty flatTorusExtended)
      (L : Fin ((p - 1) / 2) → Skein.FramedLink (𝓡∂ (2 + 1)) H.toBordismB.carrier),
      ∀ Φ : Skein.SkeinModule H.toBordismB.orientation ℂ A →ₗ[ℂ]
          PointStateSpace p A (BandedPoints.empty flatTorusExtended),
        IsSkeinVectorMap H Φ → LinearIndependent ℂ fun i =>
          Φ (Skein.SkeinModule.mk H.toBordismB.orientation ℂ A (L i)) := by
  obtain ⟨H, L, hL⟩ := TQFTSanity.exists_linearIndependent_torus p A hA
  obtain ⟨e, he⟩ := exists_isSkeinVectorMap_iff (p := p) (A := A) (S := flatTorusExtended)
  refine ⟨H, L, fun Φ hΦ => ?_⟩
  simp only [(he _ H Φ).1 hΦ]
  exact hL.map' e.toLinearMap e.ker

/-- Property. Where `θ_p` has one value the kernel of the map is the radical of the pairing: a
combination of skeins of links goes to zero exactly when, against every manifold on the other side
with a link, the same combination of the values vanishes. -/
theorem apply_sum_eq_zero_iff (hu : HasUniqueValues p A) {H : ExtendedBordismB E S}
    {Φ : Skein.SkeinModule H.toBordismB.orientation ℂ A →ₗ[ℂ]
      PointStateSpace p A (BandedPoints.empty S)}
    (hΦ : IsSkeinVectorMap H Φ) {α : Type} [Fintype α] (c : α → ℂ)
    (L : α → Skein.FramedLink (𝓡∂ (2 + 1)) H.toBordismB.carrier)
    (hT : ∀ k, (BandedPoints.empty S).IsTangle H.toBordismB.outCollar (L k)) :
    Φ (∑ k, c k • Skein.SkeinModule.mk H.toBordismB.orientation ℂ A (L k)) = 0 ↔
      ∀ (E' : {E' : ExtendedSurface // IsEmpty E'.surface.carrier})
        (N : ExtendedBordismB S E'.1) (K : Set N.toBordismB.carrier),
        (BandedPoints.empty S).IsTangle N.toBordismB.inCollar K → ∀ z : α → ℂ,
          (∀ k, PointFilling.IsGluedValue (⟨⟨E, inferInstance⟩, H, L k, hT k⟩ :
              PointFilling (BandedPoints.empty S)) p A N K (z k) ∨
            ((¬ ∃ v, PointFilling.IsGluedValue (⟨⟨E, inferInstance⟩, H, L k, hT k⟩ :
              PointFilling (BandedPoints.empty S)) p A N K v) ∧ z k = 0)) →
          ∑ k, c k * z k = 0 := by
  rw [← BandedPointsSanity.sum_smul_mk_eq_zero_iff hu (fun i => i.elim0)
    (fun k => (⟨⟨E, inferInstance⟩, H, L k, hT k⟩ :
      PointFilling (BandedPoints.empty S))) c, map_sum]
  exact Eq.congr_left (Finset.sum_congr rfl fun k _ => by rw [map_smul, hΦ.2])

/-- Property. Where the filling is connected the map sends the skein of every link into the
lattice of the connected manifolds. -/
theorem apply_mk_mem_connectedLattice {H : ExtendedBordismB E S}
    [ConnectedSpace H.toBordismB.carrier]
    {Φ : Skein.SkeinModule H.toBordismB.orientation ℂ A →ₗ[ℂ]
      PointStateSpace p A (BandedPoints.empty S)}
    (hΦ : IsSkeinVectorMap H Φ) (L : Skein.FramedLink (𝓡∂ (2 + 1)) H.toBordismB.carrier) :
    Φ (Skein.SkeinModule.mk H.toBordismB.orientation ℂ A L) ∈
      connectedLattice p A (BandedPoints.empty S) := by
  rw [hΦ.2 L (BandedPointsSanity.isTangle_empty_of_framedLink H L)]
  exact mk_mem_connectedLattice _ ‹ConnectedSpace H.toBordismB.carrier›

/-- Property. The map reads skeins of the thickened surface `F × ℝ` placed in the 3-manifold by an
embedding `ι`, as those of a handlebody are: a link goes to the vector with its image. -/
theorem apply_map_mk {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
    [IsManifold (𝓡 2) ∞ F] {o : Manifold.Orientation (𝓡 2) F} {H : ExtendedBordismB E S}
    {Φ : Skein.SkeinModule H.toBordismB.orientation ℂ A →ₗ[ℂ]
      PointStateSpace p A (BandedPoints.empty S)}
    (hΦ : IsSkeinVectorMap H Φ) {ι : F × ℝ → H.toBordismB.carrier}
    (hι : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) ∞ ι) (hι' : Function.Injective ι)
    (hιo : (Skein.thickenedOrientation o).Preserves H.toBordismB.orientation ι)
    (L : Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ))
    (hL : (BandedPoints.empty S).IsTangle H.toBordismB.outCollar (ι '' L)) :
    Φ (Skein.SkeinModule.map (Skein.thickenedOrientation o) H.toBordismB.orientation ℂ A ι
        (Skein.SkeinModule.mk (Skein.thickenedOrientation o) ℂ A L)) =
      mk p A ⟨⟨E, inferInstance⟩, H, ι '' L, hL⟩ :=
  hΦ.apply_map_mk hι hι' hιo L hL

/-- Property. The weight of the filling enters the map: where `κ` is not zero and `θ_p` has one
value, the map of the filling of weight higher by `k` is `κ ^ k` times the map. -/
theorem isSkeinVectorMap_weight (hu : HasUniqueValues p A) (hκ : kappa p A ≠ 0)
    {H : ExtendedBordismB E S}
    {Φ : Skein.SkeinModule H.toBordismB.orientation ℂ A →ₗ[ℂ]
      PointStateSpace p A (BandedPoints.empty S)}
    (hΦ : IsSkeinVectorMap H Φ) (k : ℤ) :
    IsSkeinVectorMap (⟨H.toBordismB, H.weight + k⟩ : ExtendedBordismB E S)
      (kappa p A ^ k • Φ) := by
  refine ⟨rfl, fun L hL => ?_⟩
  rw [LinearMap.smul_apply]
  exact (congrArg (kappa p A ^ k • ·) (hΦ.2 L hL)).trans
    (hu.mk_weight_add hκ ⟨⟨E, inferInstance⟩, H, L, hL⟩ k).symm

/-- Example at `p = 2`, with no hypothesis on values. At `A ^ 4 = -1`, where a circle has the value
zero, every 3-manifold with boundary has a map that carries skeins to vectors; it vanishes on every
link that is not empty. -/
theorem exists_isSkeinVectorMap_two (hA : (A : ℂ) ^ 4 = -1) (H : ExtendedBordismB E S) :
    ∃ Φ : Skein.SkeinModule H.toBordismB.orientation ℂ A →ₗ[ℂ]
        PointStateSpace 2 A (BandedPoints.empty S),
      IsSkeinVectorMap H Φ ∧ ∀ L : Skein.FramedLink (𝓡∂ (2 + 1)) H.toBordismB.carrier,
        (L : Set H.toBordismB.carrier).Nonempty →
          Φ (Skein.SkeinModule.mk H.toBordismB.orientation ℂ A L) = 0 := by
  obtain ⟨Φ, hΦ, -, h⟩ :=
    exists_isSkeinVectorMap_of_levelColours (p := 2) (by simp [levelColours]) hA H
  exact ⟨Φ, hΦ, h⟩

/-- At `p = 2` and `A ^ 4 = -1` the constant `η` is not zero. -/
theorem eta_two_ne_zero (hA : (A : ℂ) ^ 4 = -1) : eta 2 A ≠ 0 := by
  have hinv : ((A⁻¹ : ℂˣ) : ℂ) ^ 2 = -(A : ℂ) ^ 2 := by
    rw [Units.val_inv_eq_inv_val, inv_pow]
    exact inv_eq_of_mul_eq_one_right (by linear_combination -hA)
  rw [eta, hinv, sub_neg_eq_add, ← two_mul]
  exact div_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 A.ne_zero))
    (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by norm_num))))

/-- Examples at `p = 2`: the maps of the 3-ball and of a solid torus are not zero on the empty
link. -/
theorem exists_isSkeinVectorMap_two_ne_zero (hA : (A : ℂ) ^ 4 = -1) :
    (∃ (H : ExtendedBordismB ExtendedSurface.empty SpherePoints.sphereSurface)
        (Φ : Skein.SkeinModule H.toBordismB.orientation ℂ A →ₗ[ℂ]
          PointStateSpace 2 A (BandedPoints.empty SpherePoints.sphereSurface)),
      IsSkeinVectorMap H Φ ∧ Φ (Skein.SkeinModule.mk _ ℂ A ∅) ≠ 0) ∧
    ∃ (H : ExtendedBordismB ExtendedSurface.empty flatTorusExtended)
        (Φ : Skein.SkeinModule H.toBordismB.orientation ℂ A →ₗ[ℂ]
          PointStateSpace 2 A (BandedPoints.empty flatTorusExtended)),
      Nonempty (H.toBordismB.carrier ≃ₜ Manifold3.handlebody 1) ∧
      IsSkeinVectorMap H Φ ∧ Φ (Skein.SkeinModule.mk _ ℂ A ∅) ≠ 0 := by
  have hv : IsExtendedValue 2 A (extendedSphere 0) ∅ (eta 2 A) := by
    simpa using TQFTSanity.isExtendedValue_extendedSphere 2 A 0
  have hp : levelColours 2 = ∅ := by simp [levelColours]
  obtain ⟨H, -, -, -, -, -, N, j₁, j₂, hG⟩ := exists_ball_gluing
  obtain ⟨o, H', ι, -, -, -, -, N', i₁, i₂, hG', hH'⟩ := exists_solidTorusModel_handlebody
  obtain ⟨Φ, hΦ, h, -⟩ :=
    exists_isSkeinVectorMap_apply_empty_ne_zero hp hA H hG hv (eta_two_ne_zero hA)
  obtain ⟨Φ', hΦ', h', -⟩ :=
    exists_isSkeinVectorMap_apply_empty_ne_zero hp hA H' hG' hv (eta_two_ne_zero hA)
  exact ⟨⟨H, Φ, hΦ, h⟩, H', Φ', hH', hΦ', h'⟩

/-- Example at `p = 3`, the first odd case, with no hypothesis on values. At `A = exp (π i / 3)`
every 3-manifold `H` with boundary has a map that carries skeins to vectors: every link goes to the
vector of `H`, as `A + A⁻¹ = 1` and the circle is worth `1`. -/
theorem exists_isSkeinVectorMap_three (hA : (A : ℂ) = Complex.exp (Real.pi * Complex.I / 3))
    (H : ExtendedBordismB E S) :
    ∃ Φ : Skein.SkeinModule H.toBordismB.orientation ℂ A →ₗ[ℂ]
        PointStateSpace 3 A (BandedPoints.empty S),
      IsSkeinVectorMap H Φ ∧ ∀ L L',
        Φ (Skein.SkeinModule.mk H.toBordismB.orientation ℂ A L) =
          Φ (Skein.SkeinModule.mk H.toBordismB.orientation ℂ A L') := by
  let o := H.toBordismB.orientation
  have hsum := (TQFTSanity.constants_three A hA).2.2.2.2
  have hmul : (A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) = 1 := by simp
  let one : Skein.SkeinModule o ℂ A →ₗ[ℂ] ℂ := Skein.SkeinModule.lift o ℂ A (fun _ => 1)
    (fun _ _ _ => rfl) (fun _ _ _ _ => by linear_combination -hsum)
    (fun _ _ _ => by linear_combination ((A : ℂ) + ((A⁻¹ : ℂˣ) : ℂ) + 1) * hsum - 2 * hmul)
  have hone : ∀ L, one (Skein.SkeinModule.mk o ℂ A L) = 1 := fun L =>
    Skein.SkeinModule.lift_mk o ℂ A _ _ _ _ L
  -- a gluing that has a value with one link has a value with every link, and every value is `1`
  have hval : ∀ {X : ExtendedSurface} {F : PointFilling (BandedPoints.empty S)}
      {N : ExtendedBordismB S X} {K : Set N.toBordismB.carrier} {w : ℂ},
      F.IsGluedValue 3 A N K w → w = 1 := fun ⟨_, _, _, _, _, _, hv⟩ =>
    TQFTSanity.eq_one_of_isExtendedValue_three_link A hA hv
  have hlink : ∀ {L L' : Set H.toBordismB.carrier}
      (hL : (BandedPoints.empty S).IsTangle H.toBordismB.outCollar L)
      (hL' : (BandedPoints.empty S).IsTangle H.toBordismB.outCollar L') {X : ExtendedSurface}
      {N : ExtendedBordismB S X} {K : Set N.toBordismB.carrier} {w : ℂ},
      (BandedPoints.empty S).IsTangle N.toBordismB.inCollar K →
      PointFilling.IsGluedValue (P := BandedPoints.empty S) ⟨⟨E, inferInstance⟩, H, L, hL⟩
        3 A N K w →
      PointFilling.IsGluedValue (P := BandedPoints.empty S) ⟨⟨E, inferInstance⟩, H, L', hL'⟩
        3 A N K w := by
    rintro L L' hL hL' X N K w hK ⟨Y, LY, i₁, i₂, hY, -, hv⟩
    obtain ⟨LY', hLY'⟩ := BandedPoints.IsTangle.exists_framedLink_union hY.1 hL' hK
    obtain ⟨w', hw'⟩ := hv.exists_framedLink LY'
    obtain rfl : w = w' := (TQFTSanity.eq_one_of_isExtendedValue_three_link A hA hv).trans
      (TQFTSanity.eq_one_of_isExtendedValue_three_link A hA hw').symm
    exact ⟨Y, LY', i₁, i₂, hY, hLY', hw'⟩
  have h0 := BandedPointsSanity.isTangle_empty_of_framedLink H ∅
  refine ⟨one.smulRight (PointStateSpace.mk 3 A ⟨⟨E, inferInstance⟩, H, _, h0⟩),
    ⟨rfl, fun L hL => ?_⟩,
    fun L L' => by rw [LinearMap.smulRight_apply, LinearMap.smulRight_apply, hone L, hone L']⟩
  rw [LinearMap.smulRight_apply, hone L, one_smul]
  exact mk_eq_mk_of_isGluedValue fun E' N K hK =>
    ⟨fun w => ⟨hlink h0 hL hK, hlink hL h0 hK⟩, fun w w' h h' => (hval h).trans (hval h').symm⟩

/-- Values at `p = 3` and genus one, with no hypothesis on values: the map of a solid torus is not
zero, every link has the image of the empty one (`e_1 = e_0`, the relation `e_d = e_(d-1)` at
`d = 1`), and `(2 + z) / (1 - ζ)` goes into the lattice of the connected manifolds.  Where closed
3-manifolds have values, the first clause of `WRT.exists_tqft`, the map is onto the line `V_3` of
the torus. -/
theorem apply_solidTorus_three (hA : (A : ℂ) = Complex.exp (Real.pi * Complex.I / 3)) :
    ∃ (H : ExtendedBordismB ExtendedSurface.empty flatTorusExtended)
      (Φ : Skein.SkeinModule H.toBordismB.orientation ℂ A →ₗ[ℂ]
        PointStateSpace 3 A (BandedPoints.empty flatTorusExtended)),
      Nonempty (H.toBordismB.carrier ≃ₜ Manifold3.handlebody 1) ∧ IsSkeinVectorMap H Φ ∧
      Φ (Skein.SkeinModule.mk H.toBordismB.orientation ℂ A ∅) ≠ 0 ∧
      (∀ L, Φ (Skein.SkeinModule.mk H.toBordismB.orientation ℂ A L) =
          Φ (Skein.SkeinModule.mk H.toBordismB.orientation ℂ A ∅) ∧
        (1 - (A : ℂ) ^ 2)⁻¹ •
            (2 • Φ (Skein.SkeinModule.mk H.toBordismB.orientation ℂ A ∅) +
              Φ (Skein.SkeinModule.mk H.toBordismB.orientation ℂ A L)) ∈
          connectedLattice 3 A (BandedPoints.empty flatTorusExtended)) ∧
      ((∀ (E E' : ExtendedSurface) [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier]
        (X : ExtendedBordismB E E') (L : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier),
        ∃ z, IsExtendedValue 3 A X L z) → Function.Surjective Φ) := by
  obtain ⟨-, H, -, -, -, -, -, N, j₁, j₂, hG, hH⟩ := exists_solidTorusModel_handlebody
  obtain ⟨Φ, hΦ, hconst⟩ := exists_isSkeinVectorMap_three hA H
  have : ConnectedSpace H.toBordismB.carrier := by
    have := isConnected_iff_connectedSpace.1 (Manifold3.isConnected_handlebody 1)
    exact hH.some.symm.surjective.connectedSpace hH.some.symm.continuous
  set v := Φ (Skein.SkeinModule.mk H.toBordismB.orientation ℂ A ∅) with hv
  have hv0 : v ≠ 0 := fun h0 => not_isSkeinVectorMap_zero_of_isGluing (p := 3) (A := A)
    ((TQFTSanity.constants_three A hA).2.1 ▸ one_ne_zero) hG ⟨rfl, fun L hL => by
      rw [← hΦ.2 L hL, hconst L ∅, ← hv, h0, LinearMap.zero_apply]⟩
  refine ⟨H, Φ, hH, hΦ, hv0, fun L => ⟨hconst L ∅, ?_⟩, fun hex x => ?_⟩
  · have hmem : v ∈ connectedLattice 3 A (BandedPoints.empty flatTorusExtended) :=
      apply_mk_mem_connectedLattice hΦ ∅
    have hA' : IsPrimitiveRoot (A : ℂ) (2 * 3) := by
      rw [hA, show (Real.pi * Complex.I / 3 : ℂ) =
        2 * Real.pi * Complex.I / ((2 * 3 : ℕ) : ℂ) by push_cast; ring]
      exact Complex.isPrimitiveRoot_exp _ (by norm_num)
    obtain ⟨hζ, hz⟩ := IntegralRingSanity.sq_mem 3 A (by norm_num) hA'
    rw [hconst L ∅, ← hv]
    have h1 : (1 : ℂ) - (A : ℂ) ^ 2 ≠ 0 := sub_ne_zero.2 (hζ.ne_one (by norm_num)).symm
    have hcyc : (A : ℂ) ^ 4 + (A : ℂ) ^ 2 + 1 = 0 := mul_left_cancel₀ h1 (by
      linear_combination -hA'.pow_eq_one)
    have e : (1 - (A : ℂ) ^ 2)⁻¹ • (2 • v + v) = (1 - (A : ℂ) ^ 4) • v := by
      rw [two_nsmul, show v + v + v = (3 : ℂ) • v by module, smul_smul]
      refine congrArg (· • v) ((inv_mul_eq_iff_eq_mul₀ h1).2 ?_)
      linear_combination (-1 : ℂ) * hA'.pow_eq_one + hcyc * 1
    rw [e]
    exact Submodule.smul_mem _ (⟨_, sub_mem (one_mem _) (by
      rw [show (A : ℂ) ^ 4 = (A : ℂ) ^ 2 * (A : ℂ) ^ 2 by ring]; exact mul_mem hz hz)⟩ :
      integralRing 3 A) hmem
  · obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one
      (BandedPointsSanity.finrank_torus_three A hA hex) hv0 x
    exact ⟨c • Skein.SkeinModule.mk H.toBordismB.orientation ℂ A ∅, by rw [map_smul, hc]⟩

/-- **The ring of coefficients.** A map over `ℂ` gives one over every ring `R` with a unit `a` of
value `A`, from `K(H, R)` to `V_p(S)` over `R`. -/
theorem exists_isSkeinVectorMap_ring {R : Type} [CommRing R] [Algebra R ℂ] {a : Rˣ}
    (ha : algebraMap R ℂ a = A) {H : ExtendedBordismB E S}
    {Φ : Skein.SkeinModule H.toBordismB.orientation ℂ A →ₗ[ℂ]
      PointStateSpace p A (BandedPoints.empty S)} (hΦ : IsSkeinVectorMap H Φ) :
    ∃ Ψ : Skein.SkeinModule H.toBordismB.orientation R a →ₗ[R]
      PointStateSpace p A (BandedPoints.empty S) R, IsSkeinVectorMap H Ψ := by
  let _ : Module R (PointStateSpace p A (BandedPoints.empty S)) :=
    Module.compHom _ (algebraMap R ℂ)
  have hsmul : ∀ (r : R) (x : PointStateSpace p A (BandedPoints.empty S)),
      r • x = algebraMap R ℂ r • x := fun _ _ => rfl
  have : IsScalarTower R ℂ (PointStateSpace p A (BandedPoints.empty S)) :=
    ⟨fun r c x => by rw [hsmul, Algebra.smul_def, mul_smul]⟩
  have ha' : algebraMap R ℂ ((a⁻¹ : Rˣ) : R) = ((A⁻¹ : ℂˣ) : ℂ) := by
    rw [← show Units.map (algebraMap R ℂ : R →* ℂ) a = A from Units.ext ha, ← map_inv]
    rfl
  obtain ⟨f, hf, -, hinj⟩ :=
    BandedPointsSanity.exists_linearMap_complex p A (BandedPoints.empty S) R
  have hT := BandedPointsSanity.isTangle_empty_of_framedLink H
  let v (L : Skein.FramedLink (𝓡∂ (2 + 1)) H.toBordismB.carrier) :
      PointStateSpace p A (BandedPoints.empty S) R :=
    PointStateSpace.mk p A ⟨⟨E, inferInstance⟩, H, L, hT L⟩ R
  have hv : ∀ L, f (v L) = Φ (Skein.SkeinModule.mk H.toBordismB.orientation ℂ A L) := fun L =>
    (hf _).trans (hΦ.2 L (hT L)).symm
  have hi := hinj fun i => i.elim0
  refine ⟨Skein.SkeinModule.lift _ R a v (fun L L' h => hi ?_) (fun L L' L'' h => hi ?_)
    (fun L L' h => hi ?_), ha, fun L hL => Skein.SkeinModule.lift_mk _ R a _ _ _ _ L⟩
  · rw [hv, hv, Skein.SkeinModule.mk_eq_of_isotopic _ ℂ A h]
  · rw [map_add, map_smul, map_smul, hv, hv, hv, hsmul, hsmul, ha, ha',
      Skein.SkeinModule.mk_skeinTriple _ ℂ A h, map_add, map_smul, map_smul]
  · rw [map_neg, map_smul, hv, hv, hsmul, map_add, map_mul, map_mul, ha, ha',
      Skein.SkeinModule.mk_trivialUnion _ ℂ A h, map_neg, map_smul]

/-- **The weight.** The empty 3-manifold of every weight `n` has exactly one map that carries skeins
to vectors, and the functional with the value `κ ^ n` on its vector has this value at the image of
the empty link. -/
theorem exists_functional_emptyManifold :
    ∃ ψ : PointStateSpace p A (BandedPoints.empty ExtendedSurface.empty) →ₗ[ℂ] ℂ, ∀ n : ℤ,
      (∀ h, ψ (mk p A ⟨⟨ExtendedSurface.empty, inferInstance⟩, TQFTSanity.emptyManifold n, ∅, h⟩) =
        kappa p A ^ n) ∧
      ∃ Φ : Skein.SkeinModule (TQFTSanity.emptyManifold n).toBordismB.orientation ℂ A →ₗ[ℂ]
          PointStateSpace p A (BandedPoints.empty ExtendedSurface.empty),
        (∀ Ψ, IsSkeinVectorMap (TQFTSanity.emptyManifold n) Ψ ↔ Ψ = Φ) ∧
          ψ (Φ (Skein.SkeinModule.mk _ ℂ A ∅)) = kappa p A ^ n := by
  obtain ⟨ψ, hψ⟩ := BandedPointsSanity.exists_linearMap_apply_mk_emptyManifold p A
  refine ⟨ψ, fun n => ⟨hψ n, ?_⟩⟩
  have hH : IsEmpty (TQFTSanity.emptyManifold n).toBordismB.carrier :=
    inferInstanceAs (IsEmpty (emptyBordism (ClosedOrientedManifold.empty 2)
      (ClosedOrientedManifold.empty 2)).carrier)
  let o := (TQFTSanity.emptyManifold n).toBordismB.orientation
  let one : Skein.SkeinModule o ℂ A →ₗ[ℂ] ℂ := Skein.SkeinModule.lift o ℂ A (fun _ => 1)
    (fun _ _ _ => rfl) (fun _ _ _ h => isEmptyElim (h.choose 0))
    (fun _ _ h => isEmptyElim (h.choose 0))
  obtain ⟨e, he⟩ := exists_isSkeinVectorMap_iff (p := p) (A := A) (S := ExtendedSurface.empty)
  have hΦ : IsSkeinVectorMap (TQFTSanity.emptyManifold n)
      (one.smulRight (e (StateSpace.mk p A (TQFTSanity.emptyManifold n) ∅))) :=
    (he _ _ _).2 fun L => by
      rw [LinearMap.smulRight_apply, Skein.SkeinModule.lift_mk, one_smul,
        (Skein.FramedLink.eq_empty_iff L).2 (Set.eq_empty_of_isEmpty _)]
  have h := BandedPointsSanity.isTangle_empty_of_framedLink (TQFTSanity.emptyManifold n) ∅
  exact ⟨_, fun Ψ => ⟨fun hΨ => isSkeinVectorMap_unique hΨ hΦ, fun hΨ => hΨ ▸ hΦ⟩,
    (congrArg ψ (hΦ.2 ∅ h)).trans (hψ n h)⟩

/-- Value. For the empty 3-manifold the skein module over a ring `R` with the variable `a` has such
a map exactly when `a` is the unit `A`. -/
theorem exists_isSkeinVectorMap_emptyManifold_iff {R : Type} [CommRing R] [Algebra R ℂ] {a : Rˣ} :
    (∃ Φ : Skein.SkeinModule (TQFTSanity.emptyManifold 0).toBordismB.orientation R a →ₗ[R]
        PointStateSpace p A (BandedPoints.empty ExtendedSurface.empty) R,
      IsSkeinVectorMap (TQFTSanity.emptyManifold 0) Φ) ↔ algebraMap R ℂ a = A := by
  obtain ⟨ψ, hψ⟩ := exists_functional_emptyManifold (p := p) (A := A)
  obtain ⟨-, Φ, hΦ, -⟩ := hψ 0
  exact ⟨fun ⟨Ψ, hΨ⟩ => hΨ.1, fun ha => exists_isSkeinVectorMap_ring ha ((hΦ Φ).2 rfl)⟩

/-- Anti-example. For the empty 3-manifold the zero map is none, at every `p` and `A`. -/
theorem not_isSkeinVectorMap_zero :
    ¬ IsSkeinVectorMap (TQFTSanity.emptyManifold 0)
      (0 : Skein.SkeinModule (TQFTSanity.emptyManifold 0).toBordismB.orientation ℂ A →ₗ[ℂ]
        PointStateSpace p A (BandedPoints.empty ExtendedSurface.empty)) := fun h => by
  obtain ⟨ψ, hψ⟩ := exists_functional_emptyManifold (p := p) (A := A)
  obtain ⟨-, Φ, hΦ, h1⟩ := hψ 0
  rw [← (hΦ 0).1 h, LinearMap.zero_apply, map_zero, zpow_zero] at h1
  exact zero_ne_one h1

end

end WRT.IntegralLatticeSanity
