import Canon.Lemmas.HigherCat.MonoWeakEquivalence
import Canon.Lemmas.HigherCat.KanFibration
import Canon.Lemmas.HigherCat.SegalComposition
import Canon.Lemmas.InfinityCat.KanPairExtension
import Canon.PrTensor.Presentation.Proofs.Model4.Small.Approximation
import Canon.PrTensor.Presentation.Proofs.Model4.Small.Defs
import Mathlib.Logic.Small.Set

/-!
# Homotopically small Kan complexes

Homotopic smallness (`BraidedDualizability.BrTensModel.Small.IsHoSmall`) says for a Kan complex
that its set of path components and all its homotopy groups are small. It is read here with
homotopies relative to the boundary, and shown to be invariant under weak equivalences and to
pass from base and fibres to the total space.

## Main definitions

* `BraidedDualizability.BrTensModel.Small.RelHomotopic`: homotopy relative to a subobject.

## Main results

* `BraidedDualizability.BrTensModel.Small.RelHomotopic.of_transported`: maps with equal
  restriction are homotopic relative to a subobject when they are moved by homotopies with equal
  restriction to maps that are.
* `BraidedDualizability.BrTensModel.Small.isHoSmall_iff`: the form with relative homotopies.
* `BraidedDualizability.BrTensModel.Small.isHoSmall_of_small`: small simplicial sets are
  homotopically small.
* `BraidedDualizability.BrTensModel.Small.isHoSmall_congr`: invariance.
* `BraidedDualizability.BrTensModel.Small.IsHoSmall.total`,
  `BraidedDualizability.BrTensModel.Small.IsHoSmall.of_hoFibres`: a map with homotopically small
  base and homotopy fibres has a homotopically small source.
-/

universe w v

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite
  HomotopicalAlgebra SSet.modelCategoryQuillen HigherCat

namespace BraidedDualizability.BrTensModel.Small

variable {A K X Y E B : SSet.{v}}

/-- The maps `f` and `g` out of `K` are homotopic relative to `A`: some homotopy from `f` to `g`
is constant on `A`. -/
def RelHomotopic (j : A ⟶ K) (f g : K ⟶ X) : Prop :=
  ∃ H : K ⊗ Δ[1] ⟶ X, SSet.ι₀ ≫ H = f ∧ SSet.ι₁ ≫ H = g ∧ j ▷ Δ[1] ≫ H = fst _ _ ≫ j ≫ f

/-- A map is homotopic to itself relative to any subobject. -/
theorem RelHomotopic.refl (j : A ⟶ K) (f : K ⟶ X) : RelHomotopic j f f :=
  ⟨fst _ _ ≫ f, by simp [SSet.ι₀], by simp [SSet.ι₁], by simp⟩

/-- Maps that are homotopic relative to `A` agree on `A`. -/
theorem RelHomotopic.comp_eq {j : A ⟶ K} {f g : K ⟶ X} (h : RelHomotopic j f g) :
    j ≫ g = j ≫ f := by
  obtain ⟨H, -, rfl, hH⟩ := h
  rw [← SSet.ι₁_comp_assoc, hH]
  simp [SSet.ι₁]

/-- Relative homotopies can be composed with maps out of the target. -/
theorem RelHomotopic.postcomp {j : A ⟶ K} {f g : K ⟶ X} (h : RelHomotopic j f g) (φ : X ⟶ Y) :
    RelHomotopic j (f ≫ φ) (g ≫ φ) := by
  obtain ⟨H, h₀, h₁, hr⟩ := h
  exact ⟨H ≫ φ, by rw [reassoc_of% h₀], by rw [reassoc_of% h₁],
    by rw [reassoc_of% hr]⟩

/-- The degenerate edge at the vertex of a map is the edge of its constant homotopy. -/
theorem σ_mapVertex (F : K ⟶ X) :
    ((ihom K).obj X).σ 0 (InfinityCat.mapVertex F) =
      InfinityCat.mapSimplex (fst K Δ[1] ≫ F) := by
  have h : ((ihom K).obj X).σ 0 (InfinityCat.mapVertex F) =
      InfinityCat.mapSimplex (K ◁ SSet.stdSimplex.σ (0 : Fin 1) ≫ fst K Δ[0] ≫ F) := by
    unfold InfinityCat.mapVertex InfinityCat.mapSimplex
    rw [MonoidalClosed.curry_natural_left]
    exact (SSet.stdSimplex.yonedaEquiv_σ_comp _ _).symm
  rw [h, whiskerLeft_fst_assoc]

/-- Two vertices are joined by an edge over a degenerate edge. -/
def FibrewiseJoined (p : E ⟶ B) (v w : E _⦋0⦌) : Prop :=
  ∃ k : E _⦋1⦌, E.δ 1 k = v ∧ E.δ 0 k = w ∧ p.app _ k = B.σ 0 (p.app _ v)

/-- Maps with the same restriction to `A` are homotopic relative to `A` exactly when their
vertices in the simplicial set of maps are joined over a degenerate edge of the maps out of
`A`. -/
theorem relHomotopic_iff_fibrewiseJoined (j : A ⟶ K) (f g : K ⟶ X) :
    RelHomotopic j f g ↔ FibrewiseJoined ((MonoidalClosed.pre j).app X)
      (InfinityCat.mapVertex f) (InfinityCat.mapVertex g) := by
  constructor
  · rintro ⟨H, h₀, h₁, hr⟩
    refine ⟨InfinityCat.mapSimplex H, ?_, ?_, ?_⟩
    · rw [InfinityCat.δ_one_mapSimplex, h₀]
    · rw [InfinityCat.δ_zero_mapSimplex, h₁]
    · rw [InfinityCat.pre_app_mapSimplex, hr, InfinityCat.pre_app_mapVertex, σ_mapVertex]
  · rintro ⟨k, k₁, k₀, kp⟩
    obtain ⟨H, rfl⟩ := InfinityCat.mapSimplex_surjective k
    rw [InfinityCat.δ_one_mapSimplex] at k₁
    rw [InfinityCat.δ_zero_mapSimplex] at k₀
    rw [InfinityCat.pre_app_mapSimplex, InfinityCat.pre_app_mapVertex, σ_mapVertex] at kp
    exact ⟨H, InfinityCat.mapVertex_bijective.1 k₁, InfinityCat.mapVertex_bijective.1 k₀,
      InfinityCat.mapSimplex_injective kp⟩

/-- In a Kan fibration being joined over degenerate edges is symmetric. -/
theorem FibrewiseJoined.symm {p : E ⟶ B} [Fibration p] {v w : E _⦋0⦌}
    (h : FibrewiseJoined p v w) : FibrewiseJoined p w v := by
  obtain ⟨k, k₁, k₀, kp⟩ := h
  have hw : p.app _ w = p.app _ v := by
    rw [← k₀, SSet.δ_naturality_apply, kp]
    exact ConcreteCategory.congr_hom (B.δ_comp_σ_self (i := (0 : Fin 1))) _
  let T : B _⦋2⦌ := B.σ 0 (B.σ 0 (p.app _ v))
  have hT : ∀ j : Fin 3, B.δ j T = B.σ 0 (p.app _ v) := by
    intro j
    fin_cases j
    · exact ConcreteCategory.congr_hom (B.δ_comp_σ_self (i := (0 : Fin 2))) _
    · exact ConcreteCategory.congr_hom (B.δ_comp_σ_succ (i := (0 : Fin 2))) _
    · refine (ConcreteCategory.congr_hom
        (B.δ_comp_σ_of_gt (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide)) _).trans ?_
      exact congrArg (B.σ 0)
        (ConcreteCategory.congr_hom (B.δ_comp_σ_succ (i := (0 : Fin 1))) _)
  obtain ⟨R, hR, hRp⟩ := InfinityCat.exists_two_simplex_of_fibration p 0
    ![k, E.σ 0 v, k] (by
      intro j l hj hl hjl
      fin_cases j <;> fin_cases l <;>
        first
          | exact absurd rfl hj
          | exact absurd rfl hl
          | exact absurd hjl (by decide)
          | skip
      have e : E.δ 1 (E.σ 0 v) = v :=
        ConcreteCategory.congr_hom (E.δ_comp_σ_succ (i := (0 : Fin 1))) v
      exact e.trans k₁.symm)
    T (by
      intro j hj
      rw [hT]
      fin_cases j
      · exact absurd rfl hj
      · exact (SSet.σ_naturality_apply p 0 v).symm
      · exact kp.symm)
  refine ⟨E.δ 0 R, ?_, ?_, ?_⟩
  · rw [← InfinityCat.δ_zero_comp_δ_two, hR 2 (by decide)]
    exact k₀
  · rw [← InfinityCat.δ_zero_comp_δ_one, hR 1 (by decide)]
    exact ConcreteCategory.congr_hom (E.δ_comp_σ_self (i := (0 : Fin 1))) v
  · rw [SSet.δ_naturality_apply, hRp, hT, hw]

/-- In a Kan fibration being joined over degenerate edges is transitive. -/
theorem FibrewiseJoined.trans {p : E ⟶ B} [Fibration p] {u v w : E _⦋0⦌}
    (h : FibrewiseJoined p u v) (h' : FibrewiseJoined p v w) : FibrewiseJoined p u w := by
  obtain ⟨k, k₁, k₀, kp⟩ := h
  obtain ⟨l, l₁, l₀, lp⟩ := h'
  have hv : p.app _ v = p.app _ u := by
    rw [← k₀, SSet.δ_naturality_apply, kp]
    exact ConcreteCategory.congr_hom (B.δ_comp_σ_self (i := (0 : Fin 1))) _
  let T : B _⦋2⦌ := B.σ 0 (B.σ 0 (p.app _ u))
  have hT₂ : B.δ 2 T = p.app _ k := by
    refine ((ConcreteCategory.congr_hom
      (B.δ_comp_σ_of_gt (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide)) _).trans ?_).trans
        kp.symm
    exact congrArg (B.σ 0) (ConcreteCategory.congr_hom (B.δ_comp_σ_succ (i := (0 : Fin 1))) _)
  have hT₀ : B.δ 0 T = p.app _ l := by
    rw [lp, hv]
    exact ConcreteCategory.congr_hom (B.δ_comp_σ_self (i := (0 : Fin 2))) _
  obtain ⟨R, hR₂, hR₀, hRp⟩ := InfinityCat.exists_two_simplex_of_fibration_inner p k l
    (k₀.trans l₁.symm) T hT₂ hT₀
  refine ⟨E.δ 1 R, ?_, ?_, ?_⟩
  · rw [← InfinityCat.δ_one_comp_δ_two, hR₂, k₁]
  · rw [InfinityCat.δ_zero_comp_δ_one, hR₀, l₀]
  · rw [SSet.δ_naturality_apply, hRp]
    exact ConcreteCategory.congr_hom (B.δ_comp_σ_succ (i := (0 : Fin 2))) _

/-- Edges over the same edge whose ends are joined over a degenerate edge start at vertices that
are. -/
theorem FibrewiseJoined.of_edges {p : E ⟶ B} [Fibration p] {L L' : E _⦋1⦌}
    (hL : p.app _ L = p.app _ L') (h : FibrewiseJoined p (E.δ 0 L) (E.δ 0 L')) :
    FibrewiseJoined p (E.δ 1 L) (E.δ 1 L') := by
  obtain ⟨k, k₁, k₀, kp⟩ := h
  let T : B _⦋2⦌ := B.σ 1 (p.app _ L)
  obtain ⟨R, hR₂, hR₀, hRp⟩ := InfinityCat.exists_two_simplex_of_fibration_inner p L k k₁.symm T
    (ConcreteCategory.congr_hom (B.δ_comp_σ_succ (i := (1 : Fin 2))) _) (by
      rw [kp, SSet.δ_naturality_apply]
      exact ConcreteCategory.congr_hom
        (B.δ_comp_σ_of_le (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl) _)
  have hM : p.app _ (E.δ 1 R) = p.app _ L := by
    rw [SSet.δ_naturality_apply, hRp]
    exact ConcreteCategory.congr_hom (B.δ_comp_σ_self (i := (1 : Fin 2))) _
  let T' : B _⦋2⦌ := B.σ 0 (p.app _ L)
  obtain ⟨S, hS₁, hS₀, hSp⟩ := InfinityCat.exists_two_simplex_of_fibration_outer p (E.δ 1 R) L'
    (by rw [InfinityCat.δ_zero_comp_δ_one, hR₀, k₀]) T'
    ((ConcreteCategory.congr_hom (B.δ_comp_σ_succ (i := (0 : Fin 2))) _).trans hM.symm)
    ((ConcreteCategory.congr_hom (B.δ_comp_σ_self (i := (0 : Fin 2))) _).trans hL)
  refine ⟨E.δ 2 S, ?_, ?_, ?_⟩
  · rw [InfinityCat.δ_one_comp_δ_two, hS₁, ← InfinityCat.δ_one_comp_δ_two, hR₂]
  · rw [InfinityCat.δ_zero_comp_δ_two, hS₀]
  · rw [SSet.δ_naturality_apply, hSp, SSet.δ_naturality_apply p 1 L]
    exact ConcreteCategory.congr_hom
      (B.δ_comp_σ_of_gt (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide)) _

section

variable [SSet.KanComplex X] {j : A ⟶ K} [Mono j]

/-- Homotopy relative to a subobject of maps into a Kan complex is symmetric. -/
theorem RelHomotopic.symm {f g : K ⟶ X} (h : RelHomotopic j f g) : RelHomotopic j g f := by
  have := fibration_pre_app j X
  rw [relHomotopic_iff_fibrewiseJoined] at h ⊢
  exact h.symm

/-- Homotopy relative to a subobject of maps into a Kan complex is transitive. -/
theorem RelHomotopic.trans {f g h : K ⟶ X} (hfg : RelHomotopic j f g)
    (hgh : RelHomotopic j g h) : RelHomotopic j f h := by
  have := fibration_pre_app j X
  rw [relHomotopic_iff_fibrewiseJoined] at hfg hgh ⊢
  exact hfg.trans hgh

/-- If homotopies with the same restriction to `A` move two maps into a Kan complex to maps that
are homotopic relative to `A`, then so are the two maps. -/
theorem RelHomotopic.of_transported {G G' : K ⊗ Δ[1] ⟶ X} (hG : j ▷ Δ[1] ≫ G = j ▷ Δ[1] ≫ G')
    (h : RelHomotopic j (SSet.ι₁ ≫ G) (SSet.ι₁ ≫ G')) :
    RelHomotopic j (SSet.ι₀ ≫ G) (SSet.ι₀ ≫ G') := by
  have := fibration_pre_app j X
  rw [relHomotopic_iff_fibrewiseJoined, ← InfinityCat.δ_zero_mapSimplex,
    ← InfinityCat.δ_zero_mapSimplex] at h
  rw [relHomotopic_iff_fibrewiseJoined, ← InfinityCat.δ_one_mapSimplex,
    ← InfinityCat.δ_one_mapSimplex]
  exact FibrewiseJoined.of_edges
    (by rw [InfinityCat.pre_app_mapSimplex, InfinityCat.pre_app_mapSimplex, hG]) h

end

/-- A homotopy relative to a subobject is a path in the target, constant on the subobject. -/
theorem relHomotopic_iff_path (j : A ⟶ K) (f g : K ⟶ X) :
    RelHomotopic j f g ↔ ∃ R : K ⟶ pathSpace X, R ≫ pathSpace.ev X 0 = f ∧
      R ≫ pathSpace.ev X 1 = g ∧ j ≫ R = (j ≫ f) ≫ pathSpace.const X := by
  have hc : (j ≫ f) ≫ pathSpace.const X =
      MonoidalClosed.curry ((Δ[1] : SSet.{v}) ◁ (j ≫ f) ≫ snd _ X) :=
    (MonoidalClosed.curry_natural_left _ _).symm
  constructor
  · rintro ⟨H, h₀, h₁, hr⟩
    refine ⟨MonoidalClosed.curry ((β_ (Δ[1] : SSet.{v}) K).hom ≫ H), ?_, ?_, ?_⟩
    · rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry, ← lift_const_braiding,
        Category.assoc, SymmetricCategory.symmetry_assoc]
      exact h₀
    · rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry, ← lift_const_braiding,
        Category.assoc, SymmetricCategory.symmetry_assoc]
      exact h₁
    · rw [hc, ← MonoidalClosed.curry_natural_left,
        BraidedCategory.braiding_naturality_right_assoc, hr]
      congr 1
  · rintro ⟨R, h₀, h₁, hr⟩
    refine ⟨(β_ K (Δ[1] : SSet.{v})).hom ≫ MonoidalClosed.uncurry R, ?_, ?_, ?_⟩
    · rw [← h₀, pathSpace.comp_ev, ← lift_const_braiding, Category.assoc]
      rfl
    · rw [← h₁, pathSpace.comp_ev, ← lift_const_braiding, Category.assoc]
      rfl
    · rw [BraidedCategory.braiding_naturality_left_assoc, ← MonoidalClosed.uncurry_natural_left,
        hr, hc, MonoidalClosed.uncurry_curry]
      simp

/-- Homotopic smallness with homotopies relative to the boundary in place of paths. -/
theorem isHoSmall_iff : IsHoSmall.{w} X ↔ ∀ (n : ℕ) (b : (∂Δ[n] : SSet.{v}) ⟶ X),
    ∃ R : Set (Δ[n] ⟶ X), _root_.Small.{w} R ∧ (∀ r ∈ R, ∂Δ[n].ι ≫ r = b) ∧
      ∀ e : Δ[n] ⟶ X, ∂Δ[n].ι ≫ e = b → ∃ r ∈ R, RelHomotopic ∂Δ[n].ι r e := by
  refine forall_congr' fun n => forall_congr' fun b => exists_congr fun R =>
    and_congr_right fun _ => and_congr_right fun hR => forall_congr' fun e =>
      forall_congr' fun _ => exists_congr fun r => and_congr_right fun hr => ?_
  rw [relHomotopic_iff_path, hR r hr]

/-- Fillers that have, each, an index in a small type, the index determining the class up to
relative homotopy, have a small set of representatives. -/
theorem exists_small_representatives {n : ℕ} {b : (∂Δ[n] : SSet.{v}) ⟶ X} {S : Type*}
    [_root_.Small.{w} S] (Q : (Δ[n] ⟶ X) → S → Prop)
    (hQ : ∀ e : Δ[n] ⟶ X, ∂Δ[n].ι ≫ e = b → ∃ s, Q e s)
    (hQ' : ∀ e e' : Δ[n] ⟶ X, ∂Δ[n].ι ≫ e = b → ∂Δ[n].ι ≫ e' = b → ∀ s, Q e s → Q e' s →
      RelHomotopic ∂Δ[n].ι e e') :
    ∃ R : Set (Δ[n] ⟶ X), _root_.Small.{w} R ∧ (∀ r ∈ R, ∂Δ[n].ι ≫ r = b) ∧
      ∀ e : Δ[n] ⟶ X, ∂Δ[n].ι ≫ e = b → ∃ r ∈ R, RelHomotopic ∂Δ[n].ι r e := by
  let c : {s : S // ∃ e : Δ[n] ⟶ X, ∂Δ[n].ι ≫ e = b ∧ Q e s} → (Δ[n] ⟶ X) := fun s => s.2.choose
  refine ⟨Set.range c, small_range c, ?_, fun e he => ?_⟩
  · rintro _ ⟨s, rfl⟩
    exact s.2.choose_spec.1
  obtain ⟨s, hs⟩ := hQ e he
  have h : ∃ f : Δ[n] ⟶ X, ∂Δ[n].ι ≫ f = b ∧ Q f s := ⟨e, he, hs⟩
  exact ⟨c ⟨s, h⟩, ⟨_, rfl⟩, hQ' _ e h.choose_spec.1 he s h.choose_spec.2 hs⟩

/-- A simplicial set with small sets of simplices is homotopically small. -/
theorem isHoSmall_of_small (h : ∀ n, _root_.Small.{w} (X _⦋n⦌)) : IsHoSmall.{w} X := by
  refine isHoSmall_iff.2 fun n b => ?_
  have := h n
  have : _root_.Small.{w} (Δ[n] ⟶ X) := small_of_injective SSet.yonedaEquiv.injective
  exact ⟨{e | ∂Δ[n].ι ≫ e = b}, inferInstance, fun _ h => h,
    fun e he => ⟨e, he, RelHomotopic.refl _ e⟩⟩

/-- A Kan complex that is a retract up to homotopy of a homotopically small Kan complex is
homotopically small. -/
theorem IsHoSmall.of_homotopy_retract [SSet.KanComplex X] [SSet.KanComplex Y]
    (hY : IsHoSmall.{w} Y) (i : X ⟶ Y) (r : Y ⟶ X)
    (h : HomotopyClass.mk (i ≫ r) = HomotopyClass.mk (𝟙 X)) : IsHoSmall.{w} X := by
  obtain ⟨H⟩ := nonempty_homotopy_of_mk_eq h.symm
  refine isHoSmall_iff.2 fun n b => ?_
  obtain ⟨R, hR, -, hR'⟩ := isHoSmall_iff.1 hY n (b ≫ i)
  refine exists_small_representatives (S := R)
    (fun e s => RelHomotopic ∂Δ[n].ι (e ≫ i) (s : Δ[n] ⟶ Y)) ?_ ?_
  · intro e he
    obtain ⟨s, hs, hes⟩ := hR' (e ≫ i) (by rw [reassoc_of% he])
    exact ⟨⟨s, hs⟩, hes.symm⟩
  · intro e e' he he' s hs hs'
    have key := RelHomotopic.of_transported (j := ∂Δ[n].ι) (X := X) (G := e ▷ Δ[1] ≫ H.h)
      (G' := e' ▷ Δ[1] ≫ H.h)
      (by rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, he, he'])
      (by simpa [SSet.ι₁_comp_assoc] using ((hs.trans hs'.symm).postcomp r))
    simpa [SSet.ι₀_comp_assoc] using key

/-- Homotopic smallness is invariant under weak equivalences of Kan complexes. -/
theorem isHoSmall_congr [SSet.KanComplex X] [SSet.KanComplex Y] {f : X ⟶ Y}
    (hf : HigherCat.IsWeakEquivalence f) : IsHoSmall.{w} X ↔ IsHoSmall.{w} Y := by
  obtain ⟨g, hfg, hgf⟩ := hf.exists_homotopyInverse
  exact ⟨fun h => h.of_homotopy_retract g f hgf, fun h => h.of_homotopy_retract f g hfg⟩

/-- The contraction of a standard simplex onto its last vertex. -/
def simplexContraction (n : ℕ) : (Δ[n] : SSet.{v}) ⊗ Δ[1] ⟶ Δ[n] where
  app m := ↾fun z => SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun i => if SSet.stdSimplex.asOrderHom z.2 i = 0 then SSet.stdSimplex.asOrderHom z.1 i
      else Fin.last n, by
      intro i i' h
      dsimp
      have h₁ := (SSet.stdSimplex.asOrderHom z.1).monotone h
      have h₂ := (SSet.stdSimplex.asOrderHom z.2).monotone h
      by_cases hi : SSet.stdSimplex.asOrderHom z.2 i' = 0
      · rw [if_pos hi, if_pos (Fin.le_zero_iff.1 (hi ▸ h₂))]
        exact h₁
      · rw [if_neg hi]
        exact Fin.le_last _⟩)
  naturality _ _ _ := by
    ext z
    rfl

/-- The contraction of a simplex starts at the identity. -/
theorem ι₀_simplexContraction (n : ℕ) : SSet.ι₀ ≫ simplexContraction.{v} n = 𝟙 Δ[n] := by
  ext m z
  apply SSet.stdSimplex.objEquiv.injective
  ext i : 3
  show (if SSet.stdSimplex.asOrderHom ((SSet.ι₀ (X := Δ[n])).app m z).2 i = 0 then
    SSet.stdSimplex.asOrderHom z i else Fin.last n) = SSet.stdSimplex.asOrderHom z i
  exact if_pos rfl

/-- The contraction of a simplex ends at its last vertex. -/
theorem ι₁_simplexContraction (n : ℕ) :
    SSet.ι₁ ≫ simplexContraction.{v} n =
      SSet.const (SSet.stdSimplex.obj₀Equiv.symm (Fin.last n)) := by
  ext m z
  apply SSet.stdSimplex.objEquiv.injective
  ext i : 3
  show (if SSet.stdSimplex.asOrderHom ((SSet.ι₁ (X := Δ[n])).app m z).2 i = 0 then
    SSet.stdSimplex.asOrderHom z i else Fin.last n) = Fin.last n
  exact if_neg (fun h => absurd (congrArg Fin.val h) Nat.one_ne_zero)

/-- The total space of a Kan fibration with homotopically small base and fibres is homotopically
small. -/
theorem IsHoSmall.total [SSet.KanComplex B] (p : X ⟶ B) [Fibration p]
    (hB : IsHoSmall.{w} B)
    (hF : ∀ x : B _⦋0⦌, IsHoSmall.{w} (pullback p (SSet.const x : Δ[0] ⟶ B))) :
    IsHoSmall.{w} X := by
  have : SSet.KanComplex X := isFibrant_of_fibration p
  refine isHoSmall_iff.2 fun n b => ?_
  obtain ⟨RB, hRB, -, hRB'⟩ := isHoSmall_iff.1 hB n (b ≫ p)
  -- the transport of the boundary, for each representative downstairs
  let c₀ : Δ[n] ⊗ Δ[1] ⟶ Δ[n] := simplexContraction n
  have hbot : ∀ r : {r : RB // ∂Δ[n].ι ≫ (r : Δ[n] ⟶ B) = b ≫ p},
      ∃ G : (∂Δ[n] : SSet.{v}) ⊗ Δ[1] ⟶ X,
        G ≫ p = ∂Δ[n].ι ▷ Δ[1] ≫ c₀ ≫ (r.1 : Δ[n] ⟶ B) ∧ SSet.ι₀ ≫ G = b := by
    intro r
    let e : ((⊥ : (∂Δ[n] : SSet.{v}).Subcomplex) : SSet.{v}) ⊗ Δ[1] ⟶ X :=
      fst _ _ ≫ SSet.Subcomplex.isInitialBot.to X
    have hb : b ≫ p = SSet.ι₀ ≫ ∂Δ[n].ι ▷ Δ[1] ≫ c₀ ≫ (r.1 : Δ[n] ⟶ B) := by
      rw [SSet.ι₀_comp_assoc]
      conv_rhs => rw [← Category.assoc SSet.ι₀, ι₀_simplexContraction, Category.id_comp]
      exact r.2.symm
    obtain ⟨G, hG, -, hG₀⟩ := exists_lift_cylinder_of_mono
      (⊥ : (∂Δ[n] : SSet.{v}).Subcomplex).ι (∂Δ[n].ι ▷ Δ[1] ≫ c₀ ≫ (r.1 : Δ[n] ⟶ B)) e 0 b
      (by ext m ⟨⟨_, hx⟩, _⟩; simp at hx) hb (by ext m ⟨_, hx⟩; simp at hx)
    exact ⟨G, hG, hG₀⟩
  choose Gb hGb hGb₀ using hbot
  let x : {r : RB // ∂Δ[n].ι ≫ (r : Δ[n] ⟶ B) = b ≫ p} → B _⦋0⦌ := fun r =>
    (r.1 : Δ[n] ⟶ B).app _ (SSet.stdSimplex.obj₀Equiv.symm (Fin.last n))
  have hend : ∀ r : {r : RB // ∂Δ[n].ι ≫ (r : Δ[n] ⟶ B) = b ≫ p},
      SSet.ι₁ ≫ c₀ ≫ (r.1 : Δ[n] ⟶ B) =
        SSet.stdSimplex.isTerminalObj₀.from Δ[n] ≫ SSet.const (x r) := by
    intro r
    rw [← Category.assoc, ι₁_simplexContraction, SSet.comp_const, SSet.const_comp]
  have hb₁ : ∀ r : {r : RB // ∂Δ[n].ι ≫ (r : Δ[n] ⟶ B) = b ≫ p},
      (SSet.ι₁ ≫ Gb r) ≫ p =
        (∂Δ[n].ι ≫ SSet.stdSimplex.isTerminalObj₀.from Δ[n]) ≫ SSet.const (x r) := by
    intro r
    rw [Category.assoc, hGb, SSet.ι₁_comp_assoc, hend, Category.assoc]
  have hkan : ∀ y : B _⦋0⦌, SSet.KanComplex (pullback p (SSet.const y : Δ[0] ⟶ B)) := fun y => by
    have : SSet.KanComplex (Δ[0] : SSet.{v}) := kanComplex_stdSimplex_zero
    have : Fibration (pullback.snd p (SSet.const y : Δ[0] ⟶ B)) :=
      fibration_of_isPullback (IsPullback.of_hasPullback _ _)
    exact isFibrant_of_fibration (pullback.snd p (SSet.const y : Δ[0] ⟶ B))
  choose RF hRF _ hRF' using fun r => isHoSmall_iff.1 (hF (x r)) n
    (pullback.lift (SSet.ι₁ ≫ Gb r) (∂Δ[n].ι ≫ SSet.stdSimplex.isTerminalObj₀.from Δ[n])
      (hb₁ r))
  refine exists_small_representatives (S := Σ r, RF r)
    (fun e s => ∃ G : Δ[n] ⊗ Δ[1] ⟶ X, ∂Δ[n].ι ▷ Δ[1] ≫ G = Gb s.1 ∧
      RelHomotopic ∂Δ[n].ι e (SSet.ι₀ ≫ G) ∧
        RelHomotopic ∂Δ[n].ι (SSet.ι₁ ≫ G)
          ((s.2 : Δ[n] ⟶ pullback p (SSet.const (x s.1) : Δ[0] ⟶ B)) ≫ pullback.fst _ _)) ?_ ?_
  · intro e he
    obtain ⟨r, hr, hre⟩ := hRB' (e ≫ p) (by rw [reassoc_of% he])
    obtain ⟨H, hH₀, hH₁, hHr⟩ := hre.symm
    obtain ⟨G₁, hG₁, hG₁b, hG₁₀⟩ := exists_lift_cylinder_of_mono ∂Δ[n].ι H (fst _ _ ≫ b) 0 e
      (by rw [Category.assoc, hHr, reassoc_of% he]) hH₀.symm
      (by rw [he, lift_fst_assoc, Category.id_comp])
    have hG₁' : SSet.ι₀ ≫ G₁ = e := hG₁₀
    have hee : RelHomotopic ∂Δ[n].ι e (SSet.ι₁ ≫ G₁) :=
      ⟨G₁, hG₁', rfl, by rw [hG₁b, he]⟩
    have hrb : ∂Δ[n].ι ≫ r = b ≫ p := by
      rw [← hH₁, ← SSet.ι₁_comp_assoc, hHr, reassoc_of% he]
      simp [SSet.ι₁]
    obtain ⟨G, hG, hGj, hG₀⟩ := exists_lift_cylinder_of_mono ∂Δ[n].ι (c₀ ≫ r)
      (Gb ⟨⟨r, hr⟩, hrb⟩) 0 (SSet.ι₁ ≫ G₁) (hGb _)
      (by
        rw [Category.assoc, hG₁, hH₁]
        show r = SSet.ι₀ ≫ c₀ ≫ r
        rw [← Category.assoc SSet.ι₀, ι₀_simplexContraction, Category.id_comp])
      (by rw [hee.comp_eq, he]; exact (hGb₀ _).symm)
    have hGp : (SSet.ι₁ ≫ G) ≫ p =
        SSet.stdSimplex.isTerminalObj₀.from Δ[n] ≫ SSet.const (x ⟨⟨r, hr⟩, hrb⟩) := by
      rw [Category.assoc, hG, ← hend]
    obtain ⟨s, hs, hes⟩ := hRF' ⟨⟨r, hr⟩, hrb⟩ (pullback.lift _ _ hGp) (by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, ← SSet.ι₁_comp_assoc, hGj]
      · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd])
    refine ⟨⟨⟨⟨r, hr⟩, hrb⟩, ⟨s, hs⟩⟩, G, hGj, ?_, ?_⟩
    · rw [show SSet.ι₀ ≫ G = SSet.ι₁ ≫ G₁ from hG₀]
      exact hee
    · have := hkan (x ⟨⟨r, hr⟩, hrb⟩)
      have h := hes.symm.postcomp (pullback.fst _ _)
      rwa [pullback.lift_fst] at h
  · rintro e e' - - s ⟨G, hGj, hG₀, hG₁⟩ ⟨G', hGj', hG₀', hG₁'⟩
    exact hG₀.trans ((RelHomotopic.of_transported (hGj.trans hGj'.symm)
      (hG₁.trans hG₁'.symm)).trans hG₀'.symm)

/-- A Kan complex mapping to a homotopically small Kan complex with homotopically small
homotopy fibres is homotopically small. -/
theorem IsHoSmall.of_hoFibres [SSet.KanComplex X] [SSet.KanComplex B] (f : X ⟶ B)
    (hB : IsHoSmall.{w} B)
    (hF : ∀ x : B _⦋0⦌, IsHoSmall.{w} (hoPullback f (SSet.const x : Δ[0] ⟶ B))) :
    IsHoSmall.{w} X := by
  have := fibration_hoPullback_snd f (𝟙 B)
  have := kanComplex_hoPullback f (𝟙 B)
  refine (isHoSmall_congr (isWeakEquivalence_hoPullback_lift_id f)).2
    (hB.total (hoPullback.snd f (𝟙 B)) fun x => ?_)
  let c : (Δ[0] : SSet.{v}) ⟶ B := SSet.const x
  have sq := isPullback_hoPullback_map_snd c f (𝟙 B)
  have h : IsHoSmall.{w} (hoPullback f (c ≫ 𝟙 B)) := by
    rw [Category.comp_id]
    exact hF x
  have : SSet.KanComplex (Δ[0] : SSet.{v}) := kanComplex_stdSimplex_zero
  have := kanComplex_hoPullback f (c ≫ 𝟙 B)
  have : Fibration (pullback.snd (hoPullback.snd f (𝟙 B)) c) :=
    fibration_of_isPullback (IsPullback.of_hasPullback _ _)
  have : SSet.KanComplex (pullback (hoPullback.snd f (𝟙 B)) c) :=
    isFibrant_of_fibration (pullback.snd (hoPullback.snd f (𝟙 B)) c)
  exact (isHoSmall_congr (HigherCat.isWeakEquivalence_of_isIso sq.isoPullback.hom)).1 h

end BraidedDualizability.BrTensModel.Small
