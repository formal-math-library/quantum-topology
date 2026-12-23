import Canon.AlgebraicTopology.TQFT.Local.Gauge
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

open CategoryTheory Limits
open scoped Manifold ContDiff

namespace QT.Witnesses.AlgebraicTopology.TQFT.Local.Gauge

noncomputable section

section Transport

variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {M T : Type} [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace T]

/-- Charts on `T` transported along `e : T ≃ₜ M`, followed by the model change `L`. -/
@[instance_reducible]
def transportCharted (e : T ≃ₜ M) (L : E ≃L[ℝ] E') : ChartedSpace E' T where
  atlas := {c | ∃ c₀ ∈ atlas E M, c = e.toOpenPartialHomeomorph ≫ₕ c₀ ≫ₕ
    L.toHomeomorph.toOpenPartialHomeomorph}
  chartAt x := e.toOpenPartialHomeomorph ≫ₕ chartAt E (e x) ≫ₕ
    L.toHomeomorph.toOpenPartialHomeomorph
  mem_chart_source x := by simp
  chart_mem_atlas x := ⟨_, chart_mem_atlas E (e x), rfl⟩

theorem transport_chartAt (e : T ≃ₜ M) (L : E ≃L[ℝ] E') (x : T) :
    @chartAt E' _ T _ (transportCharted e L) x = e.toOpenPartialHomeomorph ≫ₕ chartAt E (e x) ≫ₕ
      L.toHomeomorph.toOpenPartialHomeomorph := rfl

omit [NormedAddCommGroup E'] [NormedSpace ℝ E'] in
theorem mem_contDiffGroupoid_self_iff (g : OpenPartialHomeomorph E E) :
    g ∈ contDiffGroupoid ∞ 𝓘(ℝ, E) ↔ ContDiffOn ℝ ∞ g g.source ∧
      ContDiffOn ℝ ∞ g.symm g.target := by
  simp [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid]

theorem conj_mem_contDiffGroupoid (L : E ≃L[ℝ] E') {g : OpenPartialHomeomorph E E}
    (hg : g ∈ contDiffGroupoid ∞ 𝓘(ℝ, E)) :
    L.toHomeomorph.toOpenPartialHomeomorph.symm ≫ₕ g ≫ₕ L.toHomeomorph.toOpenPartialHomeomorph
      ∈ contDiffGroupoid ∞ 𝓘(ℝ, E') := by
  rw [mem_contDiffGroupoid_self_iff] at hg ⊢
  refine ⟨?_, ?_⟩
  · refine L.contDiff.comp_contDiffOn (hg.1.comp L.symm.contDiff.contDiffOn ?_)
    intro x hx; simpa using hx
  · refine L.contDiff.comp_contDiffOn (hg.2.comp L.symm.contDiff.contDiffOn ?_)
    intro x hx; simpa using hx

theorem transport_isManifold [IsManifold 𝓘(ℝ, E) ∞ M] (e : T ≃ₜ M) (L : E ≃L[ℝ] E') :
    @IsManifold ℝ _ E' _ _ E' _ 𝓘(ℝ, E') ∞ T _ (transportCharted e L) := by
  let _ := transportCharted e L
  refine { compatible := ?_ }
  rintro _ _ ⟨c, hc, rfl⟩ ⟨c', hc', rfl⟩
  have h := conj_mem_contDiffGroupoid L
    (IsManifold.toHasGroupoid.compatible hc hc' : c.symm ≫ₕ c' ∈ contDiffGroupoid ∞ 𝓘(ℝ, E))
  refine (contDiffGroupoid ∞ 𝓘(ℝ, E')).mem_of_eqOnSource h ⟨?_, ?_⟩
  · ext x; simp
  · intro x hx; simp

theorem contMDiff_transport [IsManifold 𝓘(ℝ, E) ∞ M] (e : T ≃ₜ M) (L : E ≃L[ℝ] E') :
    @ContMDiff ℝ _ E' _ _ E' _ 𝓘(ℝ, E') T _ (transportCharted e L) E _ _ E _ 𝓘(ℝ, E) M _ _ ∞
      e := by
  let _ := transportCharted e L
  have _ := transport_isManifold e L
  intro x
  have hs : IsOpen (chartAt E' x).source := (chartAt E' x).open_source
  have hx : x ∈ (chartAt E' x).source := mem_chart_source E' x
  have h1 : ContMDiffOn 𝓘(ℝ, E') 𝓘(ℝ, E) ∞
      (fun y => (chartAt E (e x)).symm (L.symm (chartAt E' x y))) (chartAt E' x).source := by
    refine (contMDiffOn_chart_symm (I := 𝓘(ℝ, E))).comp
      ((L.symm.contDiff.contMDiff).comp_contMDiffOn contMDiffOn_chart) ?_
    intro y hy
    rw [transport_chartAt] at hy ⊢
    simp at hy ⊢
    exact (chartAt E (e x)).map_source hy
  refine (h1.contMDiffAt (hs.mem_nhds hx)).congr_of_eventuallyEq ?_
  filter_upwards [hs.mem_nhds hx] with y hy
  rw [transport_chartAt] at hy ⊢
  simp at hy ⊢
  exact ((chartAt E (e x)).left_inv hy).symm

theorem contMDiff_transport_symm [IsManifold 𝓘(ℝ, E) ∞ M] (e : T ≃ₜ M) (L : E ≃L[ℝ] E') :
    @ContMDiff ℝ _ E _ _ E _ 𝓘(ℝ, E) M _ _ E' _ _ E' _ 𝓘(ℝ, E') T _ (transportCharted e L) ∞
      e.symm := by
  let _ := transportCharted e L
  have _ := transport_isManifold e L
  intro z
  have hs : IsOpen (chartAt E z).source := (chartAt E z).open_source
  have hz : z ∈ (chartAt E z).source := mem_chart_source E z
  have h1 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E') ∞
      (fun y => (chartAt E' (e.symm z)).symm (L (chartAt E z y))) (chartAt E z).source := by
    refine (contMDiffOn_chart_symm (I := 𝓘(ℝ, E'))).comp
      ((L.contDiff.contMDiff).comp_contMDiffOn contMDiffOn_chart) ?_
    intro y hy
    rw [transport_chartAt]
    simp only [Homeomorph.apply_symm_apply]
    simpa using (chartAt E z).map_source hy
  refine (h1.contMDiffAt (hs.mem_nhds hz)).congr_of_eventuallyEq ?_
  filter_upwards [hs.mem_nhds hz] with y hy
  rw [transport_chartAt]
  simp only [Homeomorph.apply_symm_apply]
  simp [(chartAt E z).left_inv hy]

end Transport

section ManObj

open SmallSmoothManifoldCat

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ} {M : Type}
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SecondCountableTopology M] {j : M → ℝ}

/-- The topology on `range j` transported from `M`. -/
@[instance_reducible]
def manTop (hj : Function.Injective j) : TopologicalSpace (Pts (Set.range j)) :=
  TopologicalSpace.induced (Equiv.ofInjective j hj).symm inferInstance

omit [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SecondCountableTopology M] in
/-- `range j ≃ₜ M`. -/
def manHomeo (hj : Function.Injective j) : @Homeomorph (Pts (Set.range j)) M (manTop hj) _ :=
  @Equiv.toHomeomorphOfIsInducing _ _ (manTop hj) _ (Equiv.ofInjective j hj).symm
    (@Topology.IsInducing.induced _ _ _ _)

variable (k) in
/-- The object of `Man` with points `range j`, diffeomorphic to `M` (model changed by `L`). -/
def manObj (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin k)) (hj : Function.Injective j) :
    SmallSmoothManifoldCat :=
  letI := manTop hj
  @SmallSmoothManifoldCat.mk (Set.range j) k (manTop hj) (transportCharted (manHomeo hj) L)
    (transport_isManifold (manHomeo hj) L) (manHomeo hj).isEmbedding.t2Space
    (manHomeo hj).isEmbedding.secondCountableTopology

/-- The identification of `manObj` with `M`. -/
def manObjHomeo (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin k)) (hj : Function.Injective j) :
    manObj k L hj ≃ₜ M := manHomeo hj

theorem contMDiff_manObjHomeo (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin k))
    (hj : Function.Injective j) : ContMDiff (𝓡 (manObj k L hj).dim) 𝓘(ℝ, E) ∞ (manObjHomeo L hj) :=
  letI := manTop hj; contMDiff_transport (manHomeo hj) L

theorem contMDiff_manObjHomeo_symm (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin k))
    (hj : Function.Injective j) : ContMDiff 𝓘(ℝ, E) (𝓡 (manObj k L hj).dim) ∞
      (manObjHomeo L hj).symm :=
  letI := manTop hj; contMDiff_transport_symm (manHomeo hj) L

end ManObj

section Products

open SmallSmoothManifoldCat

/-- The point `ℝ⁰` as an object of `Man` (points `{0} ⊆ ℝ`). -/
def ptObj : SmallSmoothManifoldCat :=
  manObj 0 (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 0)))
    (j := fun _ : EuclideanSpace ℝ (Fin 0) => (0 : ℝ)) fun _ _ _ => Subsingleton.elim _ _

instance : Subsingleton ptObj :=
  (manObjHomeo (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 0)))
    (j := fun _ : EuclideanSpace ℝ (Fin 0) => (0 : ℝ)) fun _ _ _ => Subsingleton.elim _ _)
    |>.injective.subsingleton

/-- The point is terminal in `Man`. -/
def isTerminalPtObj : IsTerminal ptObj :=
  IsTerminal.ofUniqueHom (fun X => (⟨fun _ => (manObjHomeo
      (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 0)))
      (j := fun _ : EuclideanSpace ℝ (Fin 0) => (0 : ℝ)) fun _ _ _ => Subsingleton.elim _ _).symm 0,
      contMDiff_const⟩ : C^∞⟮𝓡 X.dim, X; 𝓡 ptObj.dim, ptObj⟯))
    fun _ _ => ContMDiffMap.ext fun _ => Subsingleton.elim _ _

theorem nonempty_prod_embedding : Nonempty (ℝ × ℝ ↪ ℝ) :=
  have hle : Cardinal.mk (ℝ × ℝ) ≤ Cardinal.mk ℝ := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mk_real, Cardinal.continuum_mul_self]
  by rwa [Cardinal.le_def] at hle

/-- An injection `ℝ × ℝ → ℝ`. -/
def prodEmb : ℝ × ℝ ↪ ℝ := nonempty_prod_embedding.some

variable (A B : SmallSmoothManifoldCat)

/-- The points of `A × B` as reals. -/
def prodInj : A × B → ℝ := fun p => prodEmb ((show A.set from p.1).1, (show B.set from p.2).1)

theorem prodInj_injective : Function.Injective (prodInj A B) := by
  intro p q h
  have h' := prodEmb.injective h
  simp only [Prod.mk.injEq] at h'
  obtain ⟨hfst, hsnd⟩ := h'
  refine Prod.ext ?_ ?_
  · exact Subtype.ext hfst
  · exact Subtype.ext hsnd

instance : ChartedSpace (EuclideanSpace ℝ (Fin A.dim) × EuclideanSpace ℝ (Fin B.dim)) (A × B) :=
  prodChartedSpace _ _ _ _

instance : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin A.dim) × EuclideanSpace ℝ (Fin B.dim)) ∞
    (A × B) := by
  rw [modelWithCornersSelf_prod]
  exact inferInstanceAs (IsManifold ((𝓡 A.dim).prod (𝓡 B.dim)) ∞ (A × B))

/-- The product `A × B` in `Man`, of dimension `dim A + dim B`. -/
def prodObj : SmallSmoothManifoldCat :=
  manObj (A.dim + B.dim) EuclideanSpace.finAddEquivProd.symm (prodInj_injective A B)

/-- `A × B ≃ₜ prodObj A B`. -/
def prodHomeo : prodObj A B ≃ₜ A × B :=
  manObjHomeo EuclideanSpace.finAddEquivProd.symm (prodInj_injective A B)

theorem contMDiff_prodHomeo :
    ContMDiff (𝓡 (prodObj A B).dim) ((𝓡 A.dim).prod (𝓡 B.dim)) ∞ (prodHomeo A B) := by
  rw [← modelWithCornersSelf_prod]; exact contMDiff_manObjHomeo _ _

theorem contMDiff_prodHomeo_symm :
    ContMDiff ((𝓡 A.dim).prod (𝓡 B.dim)) (𝓡 (prodObj A B).dim) ∞ (prodHomeo A B).symm := by
  rw [← modelWithCornersSelf_prod]; exact contMDiff_manObjHomeo_symm _ _

/-- The product fan in `Man`. -/
def prodFan : BinaryFan A B :=
  BinaryFan.mk (P := prodObj A B)
    (⟨fun p => (prodHomeo A B p).1, contMDiff_fst.comp (contMDiff_prodHomeo A B)⟩ :
      C^∞⟮𝓡 (prodObj A B).dim, prodObj A B; 𝓡 A.dim, A⟯)
    (⟨fun p => (prodHomeo A B p).2, contMDiff_snd.comp (contMDiff_prodHomeo A B)⟩ :
      C^∞⟮𝓡 (prodObj A B).dim, prodObj A B; 𝓡 B.dim, B⟯)

/-- The product fan is a limit. -/
def isLimitProdFan : IsLimit (prodFan A B) :=
  BinaryFan.IsLimit.mk _
    (fun {X} f g => (⟨fun x => (prodHomeo A B).symm (f x, g x),
      (contMDiff_prodHomeo_symm A B).comp (f.contMDiff.prodMk g.contMDiff)⟩ :
        C^∞⟮𝓡 X.dim, X; 𝓡 (prodObj A B).dim, prodObj A B⟯))
    (fun f g => ContMDiffMap.ext fun x => by
      change ((prodHomeo A B) ((prodHomeo A B).symm (f x, g x))).1 = f x; simp)
    (fun f g => ContMDiffMap.ext fun x => by
      change ((prodHomeo A B) ((prodHomeo A B).symm (f x, g x))).2 = g x; simp)
    (fun f g m h₁ h₂ => ContMDiffMap.ext fun x => by
      refine (prodHomeo A B).injective ?_
      change prodHomeo A B (m x) = prodHomeo A B ((prodHomeo A B).symm (f x, g x))
      rw [Homeomorph.apply_symm_apply]
      refine Prod.ext ?_ ?_
      · exact congrArg (fun φ : C^∞⟮𝓡 _, _; 𝓡 A.dim, A⟯ => φ x) h₁
      · exact congrArg (fun φ : C^∞⟮𝓡 _, _; 𝓡 B.dim, B⟯ => φ x) h₂)

instance : HasBinaryProducts SmallSmoothManifoldCat :=
  @hasBinaryProducts_of_hasLimit_pair _ _ fun {A B} => ⟨⟨⟨_, isLimitProdFan A B⟩⟩⟩

instance : HasTerminal SmallSmoothManifoldCat := isTerminalPtObj.hasTerminal

instance : HasFiniteProducts SmallSmoothManifoldCat :=
  hasFiniteProducts_of_has_binary_and_terminal

end Products

section Subcanonical

open SmallSmoothManifoldCat TopologicalSpace Opposite

/-- The chosen point of `ptObj`. -/
def ptPoint : ptObj :=
  (manObjHomeo (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 0)))
    (j := fun _ : EuclideanSpace ℝ (Fin 0) => (0 : ℝ)) fun _ _ _ => Subsingleton.elim _ _).symm 0

/-- The constant map `ptObj → Z` at `z`. -/
def cst (Z : SmallSmoothManifoldCat) (z : Z) : ptObj ⟶ Z :=
  (⟨fun _ => z, contMDiff_const⟩ : C^∞⟮𝓡 ptObj.dim, ptObj; 𝓡 Z.dim, Z⟯)

theorem cst_comp {Z Y : SmallSmoothManifoldCat} (z : Z) (g : Z ⟶ Y) : cst Z z ≫ g = cst Y (g z) :=
  rfl

/-- The open subset `U` of `Y` as an object of `Man`. -/
def openObj (Y : SmallSmoothManifoldCat) (U : Opens Y) : SmallSmoothManifoldCat :=
  manObj Y.dim (ContinuousLinearEquiv.refl ℝ _) (j := fun u : U => (show Y.set from u.1).1)
    fun _ _ h => Subtype.ext (Subtype.ext h)

/-- `openObj Y U ≃ₜ U`. -/
def openHomeo (Y : SmallSmoothManifoldCat) (U : Opens Y) : openObj Y U ≃ₜ U :=
  manObjHomeo (ContinuousLinearEquiv.refl ℝ _) _

/-- The inclusion `openObj Y U → Y`. -/
def openIncl (Y : SmallSmoothManifoldCat) (U : Opens Y) : openObj Y U ⟶ Y :=
  (⟨fun o => (openHomeo Y U o).1,
    contMDiff_subtype_val.comp (contMDiff_manObjHomeo (ContinuousLinearEquiv.refl ℝ _) _)⟩ :
    C^∞⟮𝓡 (openObj Y U).dim, openObj Y U; 𝓡 Y.dim, Y⟯)

theorem contMDiff_openHomeo_symm (Y : SmallSmoothManifoldCat) (U : Opens Y) :
    ContMDiff (𝓡 Y.dim) (𝓡 (openObj Y U).dim) ∞ (openHomeo Y U).symm :=
  contMDiff_manObjHomeo_symm (ContinuousLinearEquiv.refl ℝ _) _

theorem contMDiffAt_invFun {W X : SmallSmoothManifoldCat} [Nonempty W] (r : W ⟶ X)
    (hr : Manifold.IsSmoothOpenEmbedding r) (w : W) :
    ContMDiffAt (𝓡 X.dim) (𝓡 W.dim) ∞ (Function.invFun r) (r w) := by
  have hloc := hr.2 w
  refine hloc.localInverse_contMDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [hloc.localInverse.open_source.mem_nhds hloc.localInverse_mem_source] with z hz
  have h1 : r (hloc.localInverse z) = z := hloc.localInverse_right_inv hz
  refine hr.1.injective ?_
  rw [h1, Function.invFun_eq ⟨_, h1⟩]

/-- Evaluation of an element of `yoneda.obj N` at `op Z`. -/
def yEval {Z N : SmallSmoothManifoldCat} (φ : (yoneda.obj N).obj (op Z)) : Z ⟶ N := φ

theorem isSheafFor_yoneda (N : SmallSmoothManifoldCat) {X Y : SmallSmoothManifoldCat}
    (f : Y ⟶ X) (R : Presieve X) (hR : R ∈ openCoverPrecoverage X) :
    Presieve.IsSheafFor (yoneda.obj N) ((Sieve.generate R).pullback f).arrows := by
  obtain ⟨hR₁, hR₂⟩ := hR
  have memPt : ∀ y : Y, ((Sieve.generate R).pullback f).arrows (cst Y y) := fun y => by
    obtain ⟨W, r, hr, w, hw⟩ := hR₂ (f y)
    exact ⟨W, cst W w, r, hr, by rw [cst_comp, cst_comp, hw]⟩
  intro x hx
  have hA : ∀ (Z : SmallSmoothManifoldCat) (g : Z ⟶ Y)
      (hg : ((Sieve.generate R).pullback f).arrows g) (z : Z),
      yEval (x g hg) z = yEval (x (cst Y (g z)) (memPt _)) ptPoint :=
    fun Z g hg z => by
      have h := hx (𝟙 ptObj) (cst Z z) (memPt (g z)) hg (by rw [cst_comp]; rfl)
      exact (congrArg (fun φ : ptObj ⟶ N => φ ptPoint) h).symm
  let u : Y → N := fun y => yEval (x (cst Y y) (memPt y)) ptPoint
  have hu : ContMDiff (𝓡 Y.dim) (𝓡 N.dim) ∞ u := by
    intro y
    obtain ⟨W, r, hr, w, hw⟩ := hR₂ (f y)
    have : Nonempty W := ⟨w⟩
    let U : Opens Y := ⟨f ⁻¹' Set.range r,
      (hR₁ r hr).1.isOpen_range.preimage f.contMDiff.continuous⟩
    have hyU : y ∈ U := ⟨w, hw⟩
    let h : openObj Y U ⟶ W := (⟨fun o => Function.invFun r (f (openIncl Y U o)), fun o => by
      obtain ⟨w', hw'⟩ := (openHomeo Y U o).2
      have h1 := contMDiffAt_invFun r (hR₁ r hr) w'
      rw [hw'] at h1
      exact h1.comp (f := fun o => f (openIncl Y U o)) o
        (f.contMDiff.comp (openIncl Y U).contMDiff o)⟩ : C^∞⟮𝓡 (openObj Y U).dim, openObj Y U;
        𝓡 W.dim, W⟯)
    have hι : ((Sieve.generate R).pullback f).arrows (openIncl Y U) := by
      refine ⟨W, h, r, hr, ContMDiffMap.ext fun o => ?_⟩
      exact Function.invFun_eq (openHomeo Y U o).2
    have key : (fun p : U => u p) = yEval (x (openIncl Y U) hι) ∘ (openHomeo Y U).symm := by
      funext p
      simp only [Function.comp_apply]
      rw [hA _ (openIncl Y U) hι]
      change u p = u ((openHomeo Y U ((openHomeo Y U).symm p)).1)
      rw [Homeomorph.apply_symm_apply]
    have hs : ContMDiffAt (𝓡 Y.dim) (𝓡 N.dim) ∞ (fun p : U => u p) ⟨y, hyU⟩ := by
      rw [key]
      exact ((yEval (x (openIncl Y U) hι)).contMDiff.comp (contMDiff_openHomeo_symm Y U)) _
    exact contMDiffAt_subtype_iff.1 hs
  refine ⟨(⟨u, hu⟩ : C^∞⟮𝓡 Y.dim, Y; 𝓡 N.dim, N⟯), fun Z g hg => ?_, fun t ht => ?_⟩
  · exact ContMDiffMap.ext fun z => (hA Z g hg z).symm
  · refine ContMDiffMap.ext fun y => ?_
    have h := ht (cst Y y) (memPt y)
    exact congrArg (fun φ : ptObj ⟶ N => φ ptPoint) h

instance : SmallSmoothManifoldCat.grothendieckTopology.Subcanonical :=
  GrothendieckTopology.Subcanonical.of_isSheaf_yoneda_obj _ fun N =>
    (Precoverage.isSheaf_toGrothendieck_iff _).2 fun R hR => isSheafFor_yoneda N _ R hR

end Subcanonical

section Site

open SmallSmoothManifoldCat StructuredManifoldSite

/-- The concrete site `StMan = Man` (`ℜ = ι = 𝟭`). -/
def manSite : StructuredManifoldSite := .ofMan

/-- The real line `ℝ¹` as an object of `Man`. -/
def lineObj : SmallSmoothManifoldCat :=
  manObj 1 (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 1)))
    (j := fun v : EuclideanSpace ℝ (Fin 1) => v 0) fun v w h => by
      ext i; rw [Subsingleton.elim i 0]; exact h

/-- `lineObj ≃ₜ ℝ¹`. -/
def lineHomeo : lineObj ≃ₜ EuclideanSpace ℝ (Fin 1) := manObjHomeo _ _

/-- `ptObj ≃ₜ ℝ⁰`. -/
def ptHomeo : ptObj ≃ₜ EuclideanSpace ℝ (Fin 0) := manObjHomeo _ _

theorem isDiffeomorphicEuclidean_lineObj : lineObj.IsDiffeomorphicEuclidean 1 :=
  ⟨{ toEquiv := lineHomeo.toEquiv
     contMDiff_toFun := contMDiff_manObjHomeo _ _
     contMDiff_invFun := contMDiff_manObjHomeo_symm _ _ }⟩

theorem isDiffeomorphicEuclidean_ptObj : ptObj.IsDiffeomorphicEuclidean 0 :=
  ⟨{ toEquiv := ptHomeo.toEquiv
     contMDiff_toFun := contMDiff_manObjHomeo _ _
     contMDiff_invFun := contMDiff_manObjHomeo_symm _ _ }⟩

theorem isOpenEmbedding_id (Z : SmallSmoothManifoldCat) :
    StructuredManifoldSite.IsOpenEmbedding (S := manSite) (𝟙 Z) := by
  have : manSite.reduction.IsHomLift (manSite.reduction.map (𝟙 Z)) (𝟙 Z) := IsHomLift.map _ _
  have : IsIso (C := manSite.C) (𝟙 Z) := IsIso.id (C := manSite.C) Z
  refine ⟨Functor.IsStronglyCartesian.of_isIso (p := manSite.reduction)
    (f := manSite.reduction.map (𝟙 Z)) (𝟙 Z), ?_, ?_⟩
  · exact Topology.IsOpenEmbedding.id
  · exact (Diffeomorph.refl (𝓡 Z.dim) Z ∞).isLocalDiffeomorph

/-- The projection `ℝ¹ → ℝ⁰`. -/
def lineToPt : lineObj ⟶ ptObj := isTerminalPtObj.from lineObj

theorem isSubmersion_lineToPt : IsSubmersion (S := manSite) 1 lineToPt := by
  have hmem : Sieve.generate (fun V (a : V ⟶ lineObj) =>
      StructuredManifoldSite.IsOpenEmbedding (S := manSite) a ∧
      ∃ (D : SmallSmoothManifoldCat) (U : manSite.C) (b : U ⟶ ptObj)
        (e : V ≅ manSite.embedding.obj D ⨯ U),
        D.IsDiffeomorphicEuclidean 1 ∧ manSite.cartesian U ∧
          StructuredManifoldSite.IsOpenEmbedding (S := manSite) b ∧
          a ≫ lineToPt = e.hom ≫ prod.snd ≫ b) (𝟙 lineObj) := by
    refine ⟨lineObj, 𝟙 _, 𝟙 _, ⟨isOpenEmbedding_id _, lineObj, ptObj, 𝟙 _,
      (prod.rightUnitor lineObj).symm ≪≫ prod.mapIso (Iso.refl _)
        (terminalIsoIsTerminal isTerminalPtObj), isDiffeomorphicEuclidean_lineObj,
      ⟨0, isDiffeomorphicEuclidean_ptObj⟩, isOpenEmbedding_id _,
      isTerminalPtObj.hom_ext _ _⟩, Category.id_comp _⟩
  exact manSite.topology.covering_of_eq_top (Sieve.id_mem_iff_eq_top.1 hmem)

/-- The object `ℝ¹ → ℝ⁰` of `FEmb_1` (the trivial line bundle over a point). -/
def lineFEmb : manSite.FEmb 1 :=
  ⟨⟨Arrow.mk lineToPt, isSubmersion_lineToPt, ⟨0, isDiffeomorphicEuclidean_ptObj⟩⟩⟩

/-- The coordinate `x : ℝ¹ → ℝ`. -/
def lineCoord : lineObj → ℝ := fun t => lineHomeo t 0

theorem contMDiff_lineCoord : ContMDiff (𝓡 lineObj.dim) 𝓘(ℝ, ℝ) ∞ lineCoord :=
  (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff.contMDiff.comp
    (contMDiff_manObjHomeo _ _)

end Site

section Models

open LieGroup

/-- `dx`, the coordinate 1-form on the total space of the trivial line bundle `ℝ¹ → ℝ⁰`, an
object of `FEmb_1` over the site `StMan = Man` (Grady–Pavlov, Definition 6.2.2: a `𝔤`-valued
1-form, `𝔤 = ℝ`).
⸤Model: qt-def-groupoid-of-connections-on-the-trivial-principal-bundle-gaug#1⸥ -/
def dxForm : StructuredManifoldSite.FEmb.SmoothForm (S := manSite) (d := 1) ℝ lineFEmb where
  toFun x := mfderiv (𝓡 lineObj.dim) 𝓘(ℝ, ℝ) lineCoord x
  contMDiff := by
    let : ChartedSpace (ModelProd ℝ ℝ) (ModelProd ℝ ℝ) := chartedSpaceSelf _
    have hs : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ fun p : ModelProd ℝ ℝ => p.2 := by
      rw [← modelWithCornersSelf_prod]; exact contDiff_snd.contMDiff
    have h := hs.comp
      ((contMDiff_tangentBundleModelSpaceHomeomorph (I := 𝓘(ℝ, ℝ))).comp
        (ContMDiff.contMDiff_tangentMap contMDiff_lineCoord (m := ∞) (by simp)))
    exact h

/-- `dx` is nowhere zero: it is not the zero form. -/
theorem dxForm_toFun_ne_zero (x : lineObj) : dxForm.toFun x ≠ 0 := by
  intro h
  have hd1 : MDifferentiableAt (𝓡 lineObj.dim) 𝓘(ℝ, ℝ) lineCoord (lineHomeo.symm (lineHomeo x)) :=
    contMDiff_lineCoord.mdifferentiableAt (by simp)
  have hd2 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (𝓡 lineObj.dim) lineHomeo.symm
      (lineHomeo x) := (contMDiff_manObjHomeo_symm _ _).mdifferentiableAt (by simp)
  have hc := mfderiv_comp (lineHomeo x) hd1 hd2
  have he : lineCoord ∘ lineHomeo.symm = fun v => v 0 := funext fun v => by
    simp [lineCoord]
  rw [he, lineHomeo.symm_apply_apply, mfderiv_eq_fderiv] at hc
  have h0 : mfderiv (𝓡 lineObj.dim) 𝓘(ℝ, ℝ) lineCoord x = 0 := h
  rw [h0] at hc
  have h1 := DFunLike.congr_fun hc (EuclideanSpace.single 0 1)
  have hf : fderiv ℝ (fun v : EuclideanSpace ℝ (Fin 1) => v 0) (lineHomeo x) =
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) :=
    (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).fderiv
  rw [hf] at h1
  change (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)
    (EuclideanSpace.single 0 1) = (0 : ℝ) at h1
  simp at h1

end Models

end

end QT.Witnesses.AlgebraicTopology.TQFT.Local.Gauge
