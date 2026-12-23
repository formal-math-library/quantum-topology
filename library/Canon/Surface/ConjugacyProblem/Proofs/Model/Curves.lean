/-
The curves of a marked closed surface as classes of elements, and their crossing numbers.
-/
import Canon.Bridge.Proofs.Surface.OrientableType
import Canon.Lemmas.NormalSurfaces.Conjugacy.Sweep.Defs
import Canon.Other.Proofs.Lemmas.Manifold.FibredClass.SmoothOrientation
import Canon.Other.Proofs.Lemmas.Skein.Derivation.CrossingBracket
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.FreeHomotopy
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SmoothLoop
import Canon.Other.Proofs.Lemmas.Skein.LoopClass
import Canon.Surface.ConjugacyProblem.Proofs.Model.Classes
import Canon.Surface.CutSystem.Action.Proofs.CurveHomotopy
import Canon.Surface.DehnNielsenBaer.Proofs
import Canon.Surface.NielsenThurstonTypes.Proofs.Reducible.CurveMotion

/-!
# Curves of a marked surface

A marked surface is a closed smooth surface with an isomorphism of the surface group of its genus
with the fundamental group.  A curve is a class of elements which a smooth simple closed curve
carries; automorphisms act on curves, as every one of them is induced by a diffeomorphism.  The
crossing number of two curves is the least number of common points of curves that carry them,
which a pair in minimal position attains.

## Main definitions

* `NormalSurfaces.Conjugacy.MarkedSurface`, `MarkedSurface.Carries`, `MarkedSurface.Curve`.
* `MarkedSurface.inter`, `MarkedSurface.curveData`: the data of the sweep.

## Main results

* `MarkedSurface.exists_diffeomorph_carries`: automorphisms are induced by diffeomorphisms.
* `MarkedSurface.inter_eq_ncard`: minimal pairs attain the crossing number.
-/

noncomputable section

open Set Function Topology Canon Surface
open scoped Manifold ContDiff unitInterval
open Canon.CharacterVariety.CharacterRigidity (SurfaceGroup)

namespace NormalSurfaces.Conjugacy

/-- A closed smooth surface of genus `G`, at least two, with a marking of its group. -/
structure MarkedSurface (G : ℕ) where
  /-- The points. -/
  carrier : Type
  /-- The topology. -/
  [topologicalSpace : TopologicalSpace carrier]
  /-- The surface is separated. -/
  [t2Space : T2Space carrier]
  /-- The charts. -/
  [chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin 2)) carrier]
  /-- The charts are compatible. -/
  [isManifold : IsManifold (𝓡 2) ∞ carrier]
  /-- The base point. -/
  base : carrier
  /-- The marking. -/
  marking : SurfaceGroup G ≃* FundamentalGroup.Concat carrier base
  /-- The surface is closed of genus `G`. -/
  isOfType : IsOfType carrier G 0 0
  /-- The genus is at least two. -/
  two_le : 2 ≤ G

namespace MarkedSurface

variable {G : ℕ} (M : MarkedSurface G)

instance : TopologicalSpace M.carrier :=
  M.topologicalSpace

instance : T2Space M.carrier :=
  M.t2Space

instance : ChartedSpace (EuclideanSpace ℝ (Fin 2)) M.carrier :=
  M.chartedSpace

instance : IsManifold (𝓡 2) ∞ M.carrier :=
  M.isManifold

instance : CompactSpace M.carrier :=
  M.isOfType.compactSpace

instance : ConnectedSpace M.carrier :=
  M.isOfType.connectedSpace

instance : LocallyPathConnectedSpace M.carrier :=
  ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) M.carrier

instance : PathConnectedSpace M.carrier :=
  pathConnectedSpace_iff_connectedSpace.2 inferInstance

/-- The surface has an orientation. -/
theorem nonempty_orientation : Nonempty (ManifoldOrientation (𝓡 2) M.carrier) :=
  M.isOfType.isOrientableManifold_other.isSmoothlyOrientable

/-- The element of the fundamental group with the given name in the marking. -/
def elt (x : SurfaceGroup G) : FundamentalGroup M.carrier M.base :=
  (M.marking x).unop

/-- The marking carries inverses to inverses. -/
theorem elt_inv (x : SurfaceGroup G) : M.elt x⁻¹ = (M.elt x)⁻¹ := by
  rw [elt, map_inv, MulOpposite.unop_inv]
  rfl

/-- Only the identity names the trivial loop. -/
theorem elt_eq_one_iff {x : SurfaceGroup G} : M.elt x = 1 ↔ x = 1 := by
  rw [elt, MulOpposite.unop_eq_one_iff, map_eq_one_iff _ M.marking.injective]

/-- The marking respects and reflects conjugacy. -/
theorem isConj_elt_iff {x y : SurfaceGroup G} : IsConj (M.elt x) (M.elt y) ↔ IsConj x y := by
  constructor <;> intro h <;> obtain ⟨z, hz⟩ := isConj_iff.1 h
  · refine isConj_iff.2 ⟨(M.marking.symm (MulOpposite.op z))⁻¹, M.marking.injective ?_⟩
    simp only [map_mul, map_inv, MulEquiv.apply_symm_apply]
    refine MulOpposite.unop_injective ?_
    simpa [mul_assoc, elt] using hz
  · refine isConj_iff.2 ⟨(M.elt z)⁻¹, ?_⟩
    simp [← hz, elt, mul_assoc]

/-- The curve carries the class: a free loop of one of its elements runs along it. -/
def Carries (γ : SimpleClosedCurve (𝓡 2) M.carrier) (q : ElementClass G) : Prop :=
  ∃ x, x ≠ 1 ∧ elementClass x = q ∧ LoopRepresents γ.toFun (M.elt x)

/-- The classes which simple closed curves carry. -/
abbrev Curve : Type :=
  {q : ElementClass G // ∃ γ, M.Carries γ q}

variable {M} {γ δ : SimpleClosedCurve (𝓡 2) M.carrier} {p q : ElementClass G}

/-- A curve carries one class only. -/
theorem Carries.unique (h : M.Carries γ p) (h' : M.Carries γ q) : p = q := by
  obtain ⟨x, -, rfl, hx⟩ := h
  obtain ⟨y, -, rfl, hy⟩ := h'
  exact elementClass_eq_iff.2 (.inl (M.isConj_elt_iff.1 (hx.isConj hy)))

/-- A curve which carries a class is not null-homotopic. -/
theorem Carries.not_null (h : M.Carries γ q) (z : M.carrier) :
    ¬ LoopHomotopic γ.toFun fun _ => z := by
  obtain ⟨x, hx, -, hrep⟩ := h
  rintro ⟨H, hH, h0, h1, hper⟩
  have hk := LoopRepresents.of_homotopy (H := ⟨H, hH⟩) (fun s t => hper s t)
    (show LoopRepresents (fun t => H (0, t)) (M.elt x) by simpa only [h0] using hrep)
  simp only [ContinuousMap.coe_mk, h1] at hk
  obtain ⟨ℓ, p, hℓ, he⟩ := hk
  obtain rfl : ℓ = Path.refl z := Path.ext (funext fun t => hℓ t)
  refine hx (M.elt_eq_one_iff.1 (he.trans ?_))
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl,
    Path.Homotopic.Quotient.mk_symm]
  exact congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.trans_symm _)

/-- The reversed or kept parameter of a curve represents one of the two elements. -/
theorem exists_loopRepresents_comp_mul {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (h : M.Carries γ q) :
    ∃ x, x ≠ 1 ∧ elementClass x = q ∧
      LoopRepresents (fun t => γ.toFun (ε * t)) (M.elt x) := by
  obtain ⟨x, hx, rfl, hrep⟩ := h
  rcases hε with rfl | rfl
  · exact ⟨x, hx, rfl, by simpa using hrep⟩
  · exact ⟨x⁻¹, inv_ne_one.2 hx, elementClass_inv x,
      M.elt_inv x ▸ by simpa using hrep.reverse γ.periodic⟩

/-- Homotopic curves carry the same classes. -/
theorem Carries.of_isHomotopicTo (h : M.Carries γ q) (hh : δ.IsHomotopicTo γ) :
    M.Carries δ q := by
  obtain ⟨ε, hε, hhom⟩ := hh
  obtain ⟨x, hx, rfl, hrep⟩ := exists_loopRepresents_comp_mul hε h
  obtain ⟨H, hH, h0, h1, hper⟩ := hhom.symm
  refine ⟨x, hx, rfl, ?_⟩
  have hk := LoopRepresents.of_homotopy (H := ⟨H, hH⟩) (fun s t => hper s t)
    (show LoopRepresents (fun t => H (0, t)) (M.elt x) by simpa only [h0] using hrep)
  simpa only [ContinuousMap.coe_mk, h1] using hk

/-- Curves which carry one class are homotopic up to direction. -/
theorem Carries.isHomotopicTo (h : M.Carries γ q) (h' : M.Carries δ q) :
    γ.IsHomotopicTo δ := by
  obtain ⟨x, -, rfl, hx⟩ := h
  obtain ⟨y, -, he, hy⟩ := h'
  obtain ⟨ε, hε, hrep⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      LoopRepresents (fun t => δ.toFun (ε * t)) (M.elt x) := by
    rcases elementClass_eq_iff.1 he with h | h
    · exact ⟨1, .inl rfl, by simpa using hy.of_isConj (M.isConj_elt_iff.2 h)⟩
    · refine ⟨-1, .inr rfl, ?_⟩
      have := (hy.reverse δ.periodic).of_isConj (g' := M.elt x)
      simp only [neg_mul, one_mul]
      exact this (M.elt_inv y ▸ M.isConj_elt_iff.2 (by simpa using isConj_inv_iff.2 h))
  have hper : Periodic (fun t => δ.toFun (ε * t)) 1 := fun t => by
    rcases hε with rfl | rfl
    · simpa using δ.periodic t
    · show δ.toFun (-1 * (t + 1)) = δ.toFun (-1 * t)
      rw [← δ.periodic (-1 * (t + 1))]
      ring_nf
  obtain ⟨H, hH, hH0, hH1⟩ := hx.exists_homotopy hrep γ.periodic hper
  exact ⟨ε, hε, H, H.continuous, hH0 0 le_rfl, hH1 1 le_rfl, hH⟩

variable (M)

/-- **Automorphisms are induced by diffeomorphisms**, with one diffeomorphism for all curves. -/
theorem exists_diffeomorph_carries (φ : MulAut (SurfaceGroup G)) :
    ∃ Φ : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M.carrier, ∀ γ q, M.Carries γ q →
      M.Carries (γ.image Φ.contMDiff Φ.injective fun z =>
        (Φ.mfderivToContinuousLinearEquiv (by simp) z).injective) (φ • q) := by
  obtain ⟨f, hf, c, hc⟩ := (toOuterMulAut_surjective_proved (by have := M.two_le; omega)
    M.isOfType M.base).1 ((M.marking.symm.trans φ).trans M.marking)
  obtain ⟨Φ, K, hK, hK0, hK1⟩ := exists_diffeomorph_isotopy f
  refine ⟨Φ, fun γ q ⟨x, hx, hq, hrep⟩ => ?_⟩
  subst hq
  refine ⟨φ x, (map_ne_one_iff _ φ.injective).2 hx, rfl, ?_⟩
  obtain ⟨a, ha⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath (M.elt x))
  have hmk : FundamentalGroup.Concat.mk a = M.marking x := by
    rw [FundamentalGroup.Concat.mk, ha]
    rfl
  have hmap : LoopRepresents (fun t => f (γ t))
      (FundamentalGroup.mapOfEq (f : C(M.carrier, M.carrier)) hf (M.elt x)) :=
    hrep.mapOfEq (f : C(M.carrier, M.carrier)) hf
  have hconj : IsConj (FundamentalGroup.mapOfEq (f : C(M.carrier, M.carrier)) hf (M.elt x))
      (M.elt (φ x)) := by
    have h := congrArg MulOpposite.unop (hc a)
    rw [hmk] at h
    simp only [MulEquiv.trans_apply, MulEquiv.symm_apply_apply, MulOpposite.unop_mul,
      MulOpposite.unop_inv] at h
    have hm : (FundamentalGroup.Concat.mk ((a.map f.continuous).cast hf.symm hf.symm)).unop =
        FundamentalGroup.mapOfEq (f : C(M.carrier, M.carrier)) hf (M.elt x) := by
      rw [show M.elt x = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk a) by rw [ha],
        FundamentalGroup.mapOfEq_apply]
      rfl
    rw [hm] at h
    exact isConj_iff.2 ⟨c.unop⁻¹, by rw [inv_inv, mul_assoc]; exact h.symm⟩
  obtain ⟨H, hH, h0, h1, hper⟩ := LoopHomotopic.of_family (γ := fun t => f (γ t)) hK hK0
    (f.continuous.comp γ.contMDiff_toFun.continuous) (fun t => congrArg f (γ.periodic t))
  have hk := LoopRepresents.of_homotopy (H := ⟨H, hH⟩) (fun s t => hper s t)
    (show LoopRepresents (fun t => H (0, t)) (M.elt (φ x)) by
      simpa only [h0] using hmap.of_isConj hconj)
  simp only [ContinuousMap.coe_mk, h1, hK1] at hk
  exact hk

/-- Automorphisms act on curves. -/
instance : MulAction (MulAut (SurfaceGroup G)) M.Curve where
  smul φ c := ⟨φ • c.1, by
    obtain ⟨γ, hγ⟩ := c.2
    obtain ⟨Φ, hΦ⟩ := M.exists_diffeomorph_carries φ
    exact ⟨_, hΦ γ c.1 hγ⟩⟩
  one_smul c := Subtype.ext (one_smul _ c.1)
  mul_smul a b c := Subtype.ext (mul_smul a b c.1)

/-- The action on curves is that on classes. -/
theorem coe_smul (φ : MulAut (SurfaceGroup G)) (c : M.Curve) : (φ • c).1 = φ • c.1 :=
  rfl

/-! ### Crossing numbers -/

/-- The least number of common points of curves carrying the two classes. -/
def inter (c d : M.Curve) : ℕ :=
  sInf {n | ∃ γ δ, M.Carries γ c.1 ∧ M.Carries δ d.1 ∧ (γ.range ∩ δ.range).Finite ∧
    (γ.range ∩ δ.range).ncard = n}

variable {M}

/-- Any finite pair of carriers bounds the crossing number. -/
theorem inter_le_ncard {c d : M.Curve} (hc : M.Carries γ c.1) (hd : M.Carries δ d.1)
    (hfin : (γ.range ∩ δ.range).Finite) : M.inter c d ≤ (γ.range ∩ δ.range).ncard :=
  Nat.sInf_le ⟨γ, δ, hc, hd, hfin, rfl⟩

/-- A transverse pair in minimal position attains the crossing number. -/
theorem inter_eq_ncard {c d : M.Curve} (hc : M.Carries γ c.1) (hd : M.Carries δ d.1)
    (ht : γ.IsTransverse δ) (hmin : γ.IsMinimalWith δ) :
    M.inter c d = (γ.range ∩ δ.range).ncard := by
  obtain ⟨o⟩ := M.nonempty_orientation
  have hfin := finite_inter_range o ht
  refine le_antisymm (inter_le_ncard hc hd hfin)
    (le_csInf ⟨_, γ, δ, hc, hd, hfin, rfl⟩ ?_)
  rintro n ⟨γ', δ', hc', hd', hfin', rfl⟩
  obtain ⟨Ψ, hΨ, hΨ0, hΨ1⟩ := SimpleClosedCurve.ambientIsotopic_iUnion_of_isHomotopicTo o
    (x := fun _ : Fin 1 => γ') (y := fun _ => γ)
    (fun k l hkl => absurd (Subsingleton.elim k l) hkl) (fun _ => hc'.not_null)
    (fun k l hkl => absurd (Subsingleton.elim k l) hkl) fun _ => hc'.isHomotopicTo hc
  simp only [iUnion_const] at hΨ1
  obtain ⟨ε, hε, hhom⟩ := hd.isHomotopicTo hd'
  have hper : Periodic (fun t => δ'.toFun (ε * t)) 1 := fun t => by
    rcases hε with rfl | rfl
    · simpa using δ'.periodic t
    · show δ'.toFun (-1 * (t + 1)) = δ'.toFun (-1 * t)
      rw [← δ'.periodic (-1 * (t + 1))]
      ring_nf
  have hle := hmin _ (LoopHomotopic.trans hhom
    (LoopHomotopic.of_family (γ := fun t => δ'.toFun (ε * t)) hΨ hΨ0
      (δ'.contMDiff_toFun.continuous.comp (continuous_const.mul continuous_id)) hper))
  have hpre : (fun t => Ψ 1 (δ'.toFun (ε * t))) ⁻¹' γ.range =
      (fun t => δ'.toFun (ε * t)) ⁻¹' γ'.range := by
    ext t
    rw [mem_preimage, mem_preimage, ← hΨ1]
    exact (Ψ 1).injective.mem_set_image
  rw [hpre] at hle
  have hinj : InjOn (fun t => δ'.toFun (ε * t)) (Ico (0 : ℝ) 1) := fun s hs t ht hst => by
    obtain ⟨k, hk⟩ := δ'.injective_mod _ _ hst
    have hε1 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
    have hst' : t - s = ε * k := by linear_combination (norm := ring_nf) ε * hk + (s - t) * hε1
    have hk0 : k = 0 := by
      by_contra hne
      have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      have h2 : |t - s| < 1 :=
        abs_sub_lt_iff.2 ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
      rw [hst', abs_mul] at h2
      rcases hε with rfl | rfl <;> norm_num at h2 <;> linarith
    rw [hk0, Int.cast_zero, mul_zero] at hst'
    linarith
  have hcount : (Ico (0 : ℝ) 1 ∩ (fun t => δ'.toFun (ε * t)) ⁻¹' γ'.range).encard ≤
      (γ'.range ∩ δ'.range).encard := by
    rw [← (hinj.mono inter_subset_left).encard_image]
    exact encard_le_encard (by rintro _ ⟨t, ht, rfl⟩; exact ⟨ht.2, mem_range_self _⟩)
  have h := hle.trans hcount
  rw [← hfin'.cast_ncard_eq] at h
  exact_mod_cast h

variable (M)

/-- Two curves are carried by a pair in minimal position. -/
theorem exists_minimal_pair (c d : M.Curve) : ∃ γ δ, M.Carries γ c.1 ∧ M.Carries δ d.1 ∧
    γ.IsTransverse δ ∧ γ.IsMinimalWith δ ∧ δ.IsMinimalWith γ := by
  obtain ⟨o⟩ := M.nonempty_orientation
  obtain ⟨γ, hγ⟩ := c.2
  obtain ⟨δ, hδ⟩ := d.2
  obtain ⟨e, he, hhom⟩ := SimpleClosedCurve.exists_isMinimalFamily o ![γ, δ]
    (Fin.forall_fin_two.2 ⟨hγ.not_null, hδ.not_null⟩)
  exact ⟨e 0, e 1, hγ.of_isHomotopicTo (hhom 0), hδ.of_isHomotopicTo (hhom 1),
    he.transverse (by decide), he.minimal (by decide), he.minimal (by decide)⟩

/-- The crossing number is symmetric. -/
theorem inter_comm (c d : M.Curve) : M.inter c d = M.inter d c := by
  unfold inter
  congr 1
  ext n
  constructor <;> rintro ⟨γ, δ, h⟩ <;>
    exact ⟨δ, γ, h.2.1, h.1, by rw [Set.inter_comm]; exact h.2.2⟩

/-- A curve does not cross itself. -/
theorem inter_self (c : M.Curve) : M.inter c c = 0 := by
  obtain ⟨o⟩ := M.nonempty_orientation
  obtain ⟨γ, hγ⟩ := c.2
  obtain ⟨e, he, hcore, -⟩ := exists_annularBand_subset o isOpen_univ (subset_univ γ.range)
  have hhom : (he.parallel 1).IsHomotopicTo (he.parallel 0) := by
    refine ⟨1, .inl rfl, fun u => e (u.2, 1 - u.1), he.contMDiff.continuous.comp (by fun_prop),
      fun t => by simp [IsAnnularBand.parallel], fun t => by simp [IsAnnularBand.parallel],
      fun u t => he.periodic t _⟩
  have hdis : (he.parallel 0).range ∩ (he.parallel 1).range = ∅ :=
    (he.disjoint_parallel zero_ne_one).inter_eq
  refine Nat.le_zero.1 ((inter_le_ncard (γ := he.parallel 0) (δ := he.parallel 1) (hcore ▸ hγ)
    ((hcore ▸ hγ).of_isHomotopicTo hhom) (hdis ▸ finite_empty)).trans ?_)
  simp [hdis]

/-- Automorphisms keep crossing numbers. -/
theorem inter_smul (φ : MulAut (SurfaceGroup G)) (c d : M.Curve) :
    M.inter (φ • c) (φ • d) = M.inter c d := by
  suffices key : ∀ (ψ : MulAut (SurfaceGroup G)) (c d : M.Curve),
      M.inter (ψ • c) (ψ • d) ≤ M.inter c d from
    le_antisymm (key φ c d) (by simpa using key φ⁻¹ (φ • c) (φ • d))
  intro ψ c d
  obtain ⟨o⟩ := M.nonempty_orientation
  obtain ⟨γ, δ, hγ, hδ, ht, hmin, -⟩ := M.exists_minimal_pair c d
  obtain ⟨Φ, hΦ⟩ := M.exists_diffeomorph_carries ψ
  rw [inter_eq_ncard hγ hδ ht hmin]
  have hfin := finite_inter_range o ht
  refine (inter_le_ncard (hΦ γ c.1 hγ) (hΦ δ d.1 hδ) ?_).trans_eq ?_ <;>
    simp only [SimpleClosedCurve.range, SimpleClosedCurve.image] <;>
    rw [range_comp, range_comp, ← image_inter (f := ⇑Φ) Φ.injective]
  · exact hfin.image _
  · exact ncard_image_of_injective _ Φ.injective

/-! ### The data of the sweep -/

noncomputable instance : DecidableEq M.Curve :=
  Classical.decEq _

/-- The data of the sweep, with a family of curves in the identity marking. -/
def curveData (F₀ : Finset M.Curve) : CurveData (MulAut (SurfaceGroup G)) M.Curve where
  inter := M.inter
  len a c := classLength (a⁻¹ • c).1
  small := IsSmallOuter
  IsMulti C := ∀ x ∈ C, ∀ y ∈ C, M.inter x y = 0
  family a := F₀.image (a • ·)

/-- Lengths in a moved marking are those of the original. -/
theorem len_smul (F₀ : Finset M.Curve) (g a : MulAut (SurfaceGroup G)) (c : M.Curve) :
    (M.curveData F₀).len (g * a) (g • c) = (M.curveData F₀).len a c := by
  show classLength _ = classLength _
  rw [mul_inv_rev, mul_smul, inv_smul_smul]

/-- Every curve has positive length in every marking. -/
theorem one_le_len (F₀ : Finset M.Curve) (a : MulAut (SurfaceGroup G)) (c : M.Curve) :
    1 ≤ (M.curveData F₀).len a c := by
  obtain ⟨γ, x, hx, he, -⟩ := (a⁻¹ • c).2
  show 1 ≤ classLength _
  rw [← he]
  exact one_le_classLength hx

/-- A small change of marking stretches lengths by at most its bound. -/
theorem len_mul_le (F₀ : Finset M.Curve) {N : ℕ} {g : MulAut (SurfaceGroup G)}
    (a : MulAut (SurfaceGroup G)) (c : M.Curve) (hg : IsSmallOuter N g) :
    (M.curveData F₀).len (a * g) c ≤ N * (M.curveData F₀).len a c := by
  show classLength _ ≤ N * classLength _
  rw [mul_inv_rev, mul_smul]
  exact classLength_smul_le hg.inv _

end MarkedSurface

end NormalSurfaces.Conjugacy

end
