/-
Tests for the markings of Heegaard splittings and the functions of their words.
-/
import Canon.TopologicalTheories.SkeinFloer.SplittingMarking
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Splitting.RepresentationLocus
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Splitting.StandardMarking
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Splitting.TupleArray
import Canon.Lemmas.Manifold3.Heegaard
import Canon.Lemmas.Manifold3.HeegaardSphere
import Canon.Lemmas.Surface.StandardGroup
import Canon.Lemmas.Casson.SplittingTraceCharts
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Tests for markings of splittings

Every splitting has a marking at every point of its surface, so the three-sphere has markings of
every genus, and for its splitting of genus one there is a marking of the source's kind, with `a`
killed in the first solid torus and `b` in the second, each generating the other; pieces which do
not meet, whose common group is not that of a surface of the genus, or whose groups, on either
side, have the wrong rank, have none.  A word is read with inverse matrices at inverse
letters, the volume form is right invariant, of value one on the standard frame, and only the
trivial tuple factors through the trivial group.
-/

namespace FarTopology.SkeinFloer.SplittingMarkingSanity

open Set Topology Matrix.SpecialLinearGroup
open scoped MatrixGroups

universe u

variable {Y : Type u} [TopologicalSpace Y] {g : ℕ} {U₀ U₁ : Set Y}

/-- Every splitting has a marking at every point of the Heegaard surface. -/
theorem exists_marking [T2Space Y] (h : Manifold3.IsHeegaardSplitting g U₀ U₁)
    (x : ↥(U₀ ∩ U₁)) : ∃ μ : SplittingMarking g U₀ U₁, μ.base = x := by
  obtain ⟨e⟩ := h.nonempty_homeomorph_inter_standard
  obtain ⟨ψ⟩ := Surface.nonempty_fundamentalGroup_standard_mulEquiv g (e x)
  let σ := ((MulEquiv.ofBijective (FundamentalGroup.map (e : C(_, _)) x)
    (FundamentalGroup.map_homeomorph_bijective e x)).trans ψ).symm
  have key : ∀ {π : Type u} [Group π] (i : FundamentalGroup ↥(U₀ ∩ U₁) x →* π),
      Function.Surjective i → Nonempty (FreeGroupBasis (Fin g) π) →
      ∃ w : Fin g → FreeGroup (Fin g ⊕ Fin g),
        Function.Bijective (FreeGroup.lift fun j => i (σ (surfaceClass g (w j)))) := by
    intro π _ i hi hb
    obtain ⟨b⟩ := hb
    choose w hw using fun j => (hi.comp σ.surjective).comp (PresentedGroup.mk_surjective _)
      (b.repr.symm (FreeGroup.of j))
    refine ⟨w, ?_⟩
    have hlift : FreeGroup.lift (fun j => i (σ (surfaceClass g (w j)))) =
        b.repr.symm.toMonoidHom :=
      FreeGroup.ext_hom _ _ fun j => (FreeGroup.lift_apply_of ..).trans (hw j)
    rw [hlift]
    exact b.repr.symm.bijective
  obtain ⟨e₀, -⟩ := h.exists_homeomorph_fst
  obtain ⟨e₁, -⟩ := h.exists_homeomorph_snd
  obtain ⟨v, hv⟩ := key (inclusionMap inter_subset_left x)
    (Splitting.surjective_map_surface_fst h x)
    (Manifold3.nonempty_freeGroupBasis_of_homeomorph_handlebody e₀ _)
  obtain ⟨w, hw⟩ := key (inclusionMap inter_subset_right x)
    (Splitting.surjective_map_surface_snd h x)
    (Manifold3.nonempty_freeGroupBasis_of_homeomorph_handlebody e₁ _)
  exact ⟨⟨x, σ, v, w, hv, hw⟩, rfl⟩

/-- The three-sphere has marked splittings of every genus. -/
theorem exists_marking_sphere (g : ℕ) :
    ∃ U₀ U₁ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      Manifold3.IsHeegaardSplitting g U₀ U₁ ∧ Nonempty (SplittingMarking g U₀ U₁) := by
  obtain ⟨U₀, U₁, h⟩ := Manifold3.exists_isHeegaardSplitting_sphere g
  obtain ⟨x, hx⟩ := h.inter_nonempty
  obtain ⟨μ, -⟩ := exists_marking h ⟨x, hx⟩
  exact ⟨U₀, U₁, h, ⟨μ⟩⟩

/-- A marking as in the source: for the genus one splitting of the three-sphere standard
generators `a`, `b` can be chosen with `a` dying in the first solid torus and `b` the first word,
and with `b` dying in the second solid torus and `a` the second word. -/
theorem exists_standard_marking_clifford :
    ∃ μ : SplittingMarking 1
      {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖}
      {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖},
      (∀ i, inclusionMap inter_subset_left μ.base
        (μ.surfaceGroup (PresentedGroup.of (Sum.inl i))) = 1) ∧
      (∀ i, inclusionMap inter_subset_right μ.base
        (μ.surfaceGroup (PresentedGroup.of (Sum.inr i))) = 1) ∧
      (∀ i, μ.fstWord i = FreeGroup.of (Sum.inr i)) ∧
      ∀ i, μ.sndWord i = FreeGroup.of (Sum.inl i) := by
  obtain ⟨x, γ, hb, hk⟩ := Splitting.exists_clifford_meridian
  obtain ⟨⟨x₀, σ, v, w, hv, hw⟩, hμ⟩ := exists_marking Manifold3.isHeegaardSplitting_clifford x
  obtain rfl : x₀ = x := hμ
  exact Splitting.exists_dual_marking_one ⟨x₀, σ, v, w, hv, hw⟩ γ hb hk

/-- There is no marking when the pieces do not meet. -/
theorem isEmpty_marking_of_disjoint (h : Disjoint U₀ U₁) :
    IsEmpty (SplittingMarking g U₀ U₁) :=
  ⟨fun μ => Set.disjoint_left.1 h μ.base.2.1 μ.base.2.2⟩

/-- A circle and a point of it carry no marking of genus zero, though the point is simply
connected: the group of the first piece is not free of rank zero. -/
theorem isEmpty_marking_circle_genus_zero :
    IsEmpty (SplittingMarking 0 (univ : Set Circle) {1}) := by
  refine ⟨fun μ => ?_⟩
  have hsub : Subsingleton (FundamentalGroup ↥(univ : Set Circle) ⟨μ.base.1, μ.base.2.1⟩) :=
    μ.fst_basis.surjective.subsingleton
  let j : C(Circle, ↥(univ : Set Circle)) := ⟨fun z => ⟨z, trivial⟩, by fun_prop⟩
  have hinj : Function.Injective (FundamentalGroup.map j μ.base.1) :=
    (FundamentalGroup.map_homeomorph_bijective (Homeomorph.Set.univ Circle).symm μ.base.1).1
  have h := hinj.subsingleton
  have : Subsingleton (Multiplicative ℤ) :=
    (Circle.fundamentalGroupEquiv μ.base.1).symm.injective.subsingleton
  exact absurd (Subsingleton.elim (Multiplicative.ofAdd (1 : ℤ)) 1) (by decide)

/-- A circle and a point of it carry no marking of genus zero in the other order either: the
group of the second piece is not free of rank zero. -/
theorem isEmpty_marking_point_circle_genus_zero :
    IsEmpty (SplittingMarking 0 ({1} : Set Circle) univ) := by
  refine ⟨fun μ => ?_⟩
  have hsub : Subsingleton (FundamentalGroup ↥(univ : Set Circle) ⟨μ.base.1, μ.base.2.2⟩) :=
    μ.snd_basis.surjective.subsingleton
  let j : C(Circle, ↥(univ : Set Circle)) := ⟨fun z => ⟨z, trivial⟩, by fun_prop⟩
  have hinj : Function.Injective (FundamentalGroup.map j μ.base.1) :=
    (FundamentalGroup.map_homeomorph_bijective (Homeomorph.Set.univ Circle).symm μ.base.1).1
  have h := hinj.subsingleton
  have : Subsingleton (Multiplicative ℤ) :=
    (Circle.fundamentalGroupEquiv μ.base.1).symm.injective.subsingleton
  exact absurd (Subsingleton.elim (Multiplicative.ofAdd (1 : ℤ)) 1) (by decide)

/-- A circle, taken as both pieces, carries no marking of genus one: the group of the surface of
genus one is not infinite cyclic. -/
theorem isEmpty_marking_circle_genus_one :
    IsEmpty (SplittingMarking 1 (univ : Set Circle) univ) := by
  refine ⟨fun μ => ?_⟩
  let j : Circle ≃ₜ ↥((univ : Set Circle) ∩ univ) :=
    (Homeomorph.Set.univ Circle).symm.trans (Homeomorph.setCongr (inter_self univ).symm)
  obtain ⟨x₀, σ, v, w, hv, hw⟩ := μ
  obtain ⟨x, rfl⟩ := j.surjective x₀
  let e := (Circle.fundamentalGroupEquiv x).symm.trans
    (MulEquiv.ofBijective (FundamentalGroup.map (j : C(_, _)) x)
      (FundamentalGroup.map_homeomorph_bijective j x))
  let f : Fin 1 ⊕ Fin 1 → Multiplicative (ZMod 2 × ZMod 2) :=
    Sum.elim (fun _ => Multiplicative.ofAdd (1, 0)) fun _ => Multiplicative.ofAdd (0, 1)
  let φ : PresentedGroup ({Surface.surfaceRelator 1} : Set (FreeGroup (Fin 1 ⊕ Fin 1))) →*
      Multiplicative (ZMod 2 × ZMod 2) :=
    PresentedGroup.toGroup (f := f) (by
      intro r hr
      refine (congrArg (FreeGroup.lift f)
        ((mem_singleton_iff.1 hr).trans Splitting.surfaceRelator_one)).trans ?_
      simp [mul_comm (f (Sum.inl 0))])
  let ψ : Multiplicative ℤ →* Multiplicative (ZMod 2 × ZMod 2) :=
    φ.comp (σ.symm.toMonoidHom.comp e.toMonoidHom)
  set t := ψ (Multiplicative.ofAdd 1)
  have key : ∀ s, φ (PresentedGroup.of s) = 1 ∨ φ (PresentedGroup.of s) = t := fun s => by
    obtain ⟨y, hy⟩ := e.surjective (σ (PresentedGroup.of s))
    have h : φ (PresentedGroup.of s) = t ^ Multiplicative.toAdd y := by
      rw [show φ (PresentedGroup.of s) = ψ y by simp [ψ, hy], ← map_zpow, ← ofAdd_zsmul,
        smul_eq_mul, mul_one, ofAdd_toAdd]
    have h2 : t ^ (2 : ℤ) = 1 := by
      have hK : ∀ u : Multiplicative (ZMod 2 × ZMod 2), u * u = 1 := by decide
      rw [zpow_two]
      exact hK t
    rcases Int.even_or_odd (Multiplicative.toAdd y) with ⟨n, hn⟩ | ⟨n, hn⟩
    · left
      rw [h, hn, ← two_mul, zpow_mul, h2, one_zpow]
    · right
      rw [h, hn, zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]
  have h0 := key (Sum.inl 0)
  have h1 := key (Sum.inr 0)
  simp only [φ, PresentedGroup.toGroup.of, f, Sum.elim_inl, Sum.elim_inr] at h0 h1
  have hu : ∀ u : Multiplicative (ZMod 2 × ZMod 2),
      (Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2) = 1 ∨ Multiplicative.ofAdd (1, 0) = u) →
        (Multiplicative.ofAdd ((0, 1) : ZMod 2 × ZMod 2) = 1 ∨
          Multiplicative.ofAdd (0, 1) = u) → False := by
    decide
  exact hu t h0 h1

/-- The value of a word at a tuple in `SL₂(ℂ)` is a product of entries and adjugates. -/
theorem coe_freeGroup_lift {κ : Type*} [DecidableEq κ] (y : κ → SL(2, ℂ)) (w : FreeGroup κ) :
    (FreeGroup.lift y w).1 =
      (w.toWord.map fun a => bif a.2 then (y a.1).1 else (y a.1).1.adjugate).prod := by
  let c : SL(2, ℂ) →* Matrix (Fin 2) (Fin 2) ℂ :=
    { toFun := fun A => A.1, map_one' := rfl, map_mul' := fun _ _ => rfl }
  conv_lhs => rw [← FreeGroup.mk_toWord (x := w), FreeGroup.lift_mk]
  show c _ = _
  rw [map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun a _ => ?_
  rcases a with ⟨k, b⟩
  cases b <;> simp [c, Matrix.SpecialLinearGroup.coe_inv]

/-- At a tuple in `SL₂(ℂ)` the value of a word is its value in the group. -/
theorem wordArray_tupleArray (z : Fin g ⊕ Fin g → SL(2, ℂ)) (w : FreeGroup (Fin g ⊕ Fin g)) :
    wordArray w (tupleArray z) = (FreeGroup.lift z w).1 := by
  rw [coe_freeGroup_lift]
  rfl

/-- An inverse letter is read as the inverse matrix. -/
theorem wordArray_inv_of (A : SL(2, ℂ)) (s : Fin g ⊕ Fin g) :
    wordArray (FreeGroup.of s)⁻¹ (fun _ => A.1) = (A⁻¹).1 :=
  (wordArray_tupleArray (fun _ => A) _).trans
    (congrArg Subtype.val (by rw [map_inv, FreeGroup.lift_apply_of]))

/-- For one letter the volume form takes the value one on the standard frame `H, E, F` of
`sl₂(ℂ)`, translated on the right to any point of `SL₂(ℂ)`. -/
theorem wordVolume_rightTranslate (A : SL(2, ℂ)) :
    wordVolume (fun _ : Fin 1 => FreeGroup.of (Sum.inl 0)) (fun _ => A.1)
      (fun r _ => ![!![(1 : ℂ), 0; 0, -1], !![0, 1; 0, 0], !![0, 0; 1, 0]]
        (finProdFinEquiv.symm r).2 * A.1) = 1 := by
  have hf : wordArray (FreeGroup.of (Sum.inl (0 : Fin 1))) =
      fun x : SurfaceTuple 1 => x (Sum.inl 0) := by
    funext x
    simp [wordArray, matrixAt]
    rfl
  have key : ∀ (v : Matrix (Fin 2) (Fin 2) ℂ) (r : Fin (1 * 3)),
      wordDeriv (fun _ : Fin 1 => FreeGroup.of (Sum.inl 0)) (fun _ => A.1) (fun _ => v * A.1) r =
        tracelessCoord v (finProdFinEquiv.symm r).2 := by
    intro v r
    have hd : HasFDerivAt (fun x : SurfaceTuple 1 => x (Sum.inl 0))
        (ContinuousLinearMap.proj (Sum.inl 0)) (fun _ => A.1) :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ⊕ Fin 1 => Fin 2 → Fin 2 → ℂ)
        (Sum.inl 0)).hasFDerivAt
    show tracelessCoord (Matrix.of (fderiv ℂ (wordArray (FreeGroup.of (Sum.inl (0 : Fin 1))))
      (fun _ => A.1) fun _ => v * A.1) * (Matrix.of (wordArray (FreeGroup.of (Sum.inl (0 : Fin 1)))
        fun _ => A.1)).adjugate) _ = _
    rw [hf, hd.fderiv]
    show tracelessCoord (v * A.1 * A.1.adjugate) _ = _
    rw [Matrix.mul_assoc, Matrix.mul_adjugate, A.2, one_smul, Matrix.mul_one]
  refine (Eq.trans ?_ (Matrix.det_one (R := ℂ) (n := Fin (1 * 3))))
  refine congrArg (⇑(Matrix.detRowAlternating (R := ℂ) (n := Fin (1 * 3))))
    (funext fun r => funext fun r' => ?_)
  refine ((key _ r').trans ?_).trans (Matrix.one_apply).symm
  obtain ⟨⟨j₁, a₁⟩, rfl⟩ := finProdFinEquiv.surjective r
  obtain ⟨⟨j₂, a₂⟩, rfl⟩ := finProdFinEquiv.surjective r'
  simp only [Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq,
    Subsingleton.elim j₁ j₂, true_and]
  fin_cases a₁ <;> fin_cases a₂ <;> simp [tracelessCoord]

/-- Only the tuple of identities factors through the trivial group. -/
theorem factoringTuples_trivial {x : SurfaceTuple 1}
    (hx : x ∈ factoringTuples (1 : PresentedGroup
      ({Surface.surfaceRelator 1} : Set (FreeGroup (Fin 1 ⊕ Fin 1))) →* PUnit))
    (s : Fin 1 ⊕ Fin 1) : matrixAt x s = 1 := by
  obtain ⟨-, ρ, hρ⟩ := hx
  rw [hρ, show ((1 : _ →* PUnit) (PresentedGroup.of s)) = 1 from rfl, map_one]
  rfl

/-- If a homomorphism kills every `aᵢ`, the tuples factoring through it have `Aᵢ = 1`. -/
theorem factoringTuples_kills_inl {π : Type u} [Group π]
    (ι : PresentedGroup ({Surface.surfaceRelator g} : Set (FreeGroup (Fin g ⊕ Fin g))) →* π)
    (ha : ∀ i, ι (PresentedGroup.of (Sum.inl i)) = 1) {x : SurfaceTuple g}
    (hx : x ∈ factoringTuples ι) (i : Fin g) : matrixAt x (Sum.inl i) = 1 := by
  obtain ⟨-, ρ, hρ⟩ := hx
  rw [hρ, ha, map_one]
  rfl

end FarTopology.SkeinFloer.SplittingMarkingSanity
