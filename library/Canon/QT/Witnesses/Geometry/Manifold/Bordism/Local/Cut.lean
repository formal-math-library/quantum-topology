import Canon.Geometry.Manifold.Bordism.Local.Cut
import Mathlib.Analysis.Real.Cardinality
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus


open CategoryTheory Limits
open Topology Set Simplicial
open scoped Manifold ContDiff

noncomputable section

namespace QT.Witnesses.Geometry.Manifold.Bordism.Local.Cut

open SmallSmoothManifoldCat (Pts)

section Point

instance :
    Unique (Pts {0}) :=
  inferInstanceAs (Unique ({0} : Set ℝ))

def point :
    SmallSmoothManifoldCat :=
  letI := (⊥ : TopologicalSpace (Pts {0}))
  haveI := (⟨rfl⟩ : DiscreteTopology (Pts {0}))
  letI :
      ChartedSpace (EuclideanSpace ℝ (Fin 0)) (Pts {0}) :=
    (Homeomorph.homeomorphOfUnique (Pts {0})
      (EuclideanSpace ℝ (Fin 0))).toOpenPartialHomeomorph.singletonChartedSpace (by simp)
  haveI :
      IsManifold (𝓡 0) ∞ (Pts {0}) :=
    (Homeomorph.homeomorphOfUnique (Pts {0})
      (EuclideanSpace ℝ (Fin 0))).toOpenPartialHomeomorph.isManifold_singleton (by simp)
  { set := {0}, dim := 0 }

instance :
    Unique point :=
  inferInstanceAs (Unique (Pts {0}))

theorem point_isDiffeomorphicEuclidean_zero : point.IsDiffeomorphicEuclidean 0 := by
  refine ⟨⟨Equiv.ofUnique _ _, ?_, ?_⟩⟩
  · exact contMDiff_of_subsingleton
  · exact contMDiff_of_subsingleton

def pt {M : SmallSmoothManifoldCat} (p : M) :
    point ⟶ M :=
  ContMDiffMap.const p

theorem pt_comp {M N : SmallSmoothManifoldCat} (p : M) (r : M ⟶ N) : pt p ≫ r = pt (r p) := by
  refine ContMDiffMap.ext fun _ => ?_
  exact rfl

end Point

section Transport

variable {E : Type} [NormedAddCommGroup E]
variable [NormedSpace ℝ E] {H : Type}
variable [TopologicalSpace H] (J : ModelWithCorners ℝ E H)
variable [J.Boundaryless] {X : Type}
variable [TopologicalSpace X] [ChartedSpace H X]
variable [IsManifold J ∞ X] [T2Space X]
variable [SecondCountableTopology X] (d : ℕ)
variable (A : E ≃L[ℝ] EuclideanSpace ℝ (Fin d))
variable (e : X → ℝ) (he : Function.Injective e)

def ptsEquiv :
    Pts (Set.range e) ≃ X :=
  (Equiv.ofInjective e he).symm

@[reducible]
def ptsTop :
    TopologicalSpace (Pts (Set.range e)) :=
  TopologicalSpace.induced (ptsEquiv e he) ‹_›

def ptsHomeo :
    letI := ptsTop e he
    Pts (Set.range e) ≃ₜ X :=
  letI := ptsTop e he
  (ptsEquiv e he).toHomeomorphOfIsInducing ⟨rfl⟩

def modelHomeo :
    H ≃ₜ EuclideanSpace ℝ (Fin d) :=
  J.toHomeomorph.trans A.toHomeomorph

@[reducible] def ptsCharted :
    @ChartedSpace (EuclideanSpace ℝ (Fin d)) _ (Pts (Set.range e)) (ptsTop e he) :=
  letI := ptsTop e he
  { atlas := {c | ∃ b ∈ atlas H X, c = (ptsHomeo e he).toOpenPartialHomeomorph ≫ₕ b ≫ₕ
      (modelHomeo J d A).toOpenPartialHomeomorph}
    chartAt y := (ptsHomeo e he).toOpenPartialHomeomorph ≫ₕ chartAt H (ptsHomeo e he y) ≫ₕ
      (modelHomeo J d A).toOpenPartialHomeomorph
    mem_chart_source y := by simp
    chart_mem_atlas y := ⟨_, chart_mem_atlas H _, rfl⟩ }

omit [SecondCountableTopology X] [T2Space X] in
theorem ptsIsManifold :
    letI := ptsTop e he
    letI := ptsCharted J d A e he
    IsManifold (𝓡 d) ∞ (Pts (Set.range e)) := by
  let _ := ptsTop e he
  let _ := ptsCharted J d A e he
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨b, hb, rfl⟩ ⟨c, hc, rfl⟩
  have hbc := (HasGroupoid.compatible (G := contDiffGroupoid ∞ J) hb hc).1
  simp only [contDiffPregroupoid, J.range_eq_univ, Set.inter_univ] at hbc
  have hA : ContDiffOn ℝ ∞ (A ∘ (J ∘ (b.symm ≫ₕ c) ∘ J.symm) ∘ A.symm)
      (A.symm ⁻¹' (J.symm ⁻¹' (b.symm ≫ₕ c).source)) :=
    A.contDiff.comp_contDiffOn (hbc.comp A.symm.contDiff.contDiffOn (fun _ hy => hy))
  simp only [Function.id_comp, Function.comp_id, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, Set.preimage_id, Set.range_id, Set.inter_univ]
  refine (hA.mono ?_).congr ?_
  all_goals intro y hy
  · simpa [mfld_simps, modelHomeo, ModelWithCorners.toHomeomorph_symm_apply] using hy
  · simp [mfld_simps, modelHomeo, ModelWithCorners.toHomeomorph_symm_apply]

def ofEmbedding :
    SmallSmoothManifoldCat :=
  letI := ptsTop e he
  letI := ptsCharted J d A e he
  haveI := ptsIsManifold J d A e he
  haveI : T2Space (Pts (Set.range e)) :=
    (ptsHomeo e he).isEmbedding.t2Space
  haveI : SecondCountableTopology (Pts (Set.range e)) :=
    (ptsHomeo e he).isInducing.secondCountableTopology
  { set := Set.range e, dim := d }

theorem ofEmbedding_dim :
    (ofEmbedding J d A e he).dim = d :=
  rfl

instance ofEmbedding.instChartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin d))
    (ofEmbedding J d A e he) :=
  (ofEmbedding J d A e he).chartedSpace

instance ofEmbedding.instIsManifold :
    IsManifold (𝓡 d) ∞ (ofEmbedding J d A e he) :=
  (ofEmbedding J d A e he).isManifold

def ofEmbedding.homeo :
    ofEmbedding J d A e he ≃ₜ X :=
  ptsHomeo e he

theorem ofEmbedding.chartAt_eq (y : ofEmbedding J d A e he) :
    chartAt (EuclideanSpace ℝ (Fin d)) y =
      (ofEmbedding.homeo J d A e he).toOpenPartialHomeomorph ≫ₕ
        chartAt H (ofEmbedding.homeo J d A e he y) ≫ₕ
          (modelHomeo J d A).toOpenPartialHomeomorph :=
  rfl

def ofEmbedding.diffeo :
    Diffeomorph (𝓡 d) J (ofEmbedding J d A e he) X ∞ where
  toEquiv := (ofEmbedding.homeo J d A e he).toEquiv
  contMDiff_toFun y := by
    have hU := (chartAt (EuclideanSpace ℝ (Fin d)) y).open_source.mem_nhds
      (mem_chart_source (EuclideanSpace ℝ (Fin d)) y)
    have hcomp :=
      (contMDiffOn_extChartAt_symm (I := J) (n := ∞) (ofEmbedding.homeo J d A e he y)).comp
      ((A.symm.contDiff (n := ∞)).contMDiff.contMDiffOn.comp (t := Set.univ)
        (contMDiffOn_chart (I := 𝓡 d) (n := ∞) (x := y)) (fun _ _ => Set.mem_univ _)) ?_
    swap
    · intro u hu
      rw [ofEmbedding.chartAt_eq] at hu
      simp [mfld_simps, modelHomeo, ofEmbedding.chartAt_eq] at hu ⊢
      exact OpenPartialHomeomorph.map_source _ hu
    · refine (hcomp.contMDiffAt hU).congr_of_eventuallyEq ?_
      filter_upwards [hU] with u hu
      rw [ofEmbedding.chartAt_eq] at hu
      simp [mfld_simps, modelHomeo, ofEmbedding.chartAt_eq] at hu ⊢
      exact (OpenPartialHomeomorph.left_inv _ hu).symm
  contMDiff_invFun y := by
    let w := (ofEmbedding.homeo J d A e he).symm y
    have hw : ofEmbedding.homeo J d A e he w = y := Homeomorph.apply_symm_apply _ y
    have hU : (chartAt H y).source ∈ 𝓝 y :=
      (chartAt H y).open_source.mem_nhds (mem_chart_source H y)
    have hcomp := (contMDiffOn_chart_symm (I := 𝓡 d) (n := ∞) (x := w)).comp
      ((A.contDiff (n := ∞)).contMDiff.contMDiffOn.comp (t := Set.univ)
        (contMDiffOn_extChartAt (I := J) (n := ∞) (x := y)) (fun _ _ => Set.mem_univ _)) ?_
    swap
    · intro u hu
      simp [mfld_simps, modelHomeo, ofEmbedding.chartAt_eq, w, hw] at hu ⊢
      exact OpenPartialHomeomorph.map_source _ hu
    · refine (hcomp.contMDiffAt hU).congr_of_eventuallyEq ?_
      filter_upwards [hU] with u hu
      simp [mfld_simps, modelHomeo, ofEmbedding.chartAt_eq, w, hw] at hu ⊢
      exact (OpenPartialHomeomorph.left_inv _ hu).symm

end Transport

section Products


def isTerminalPoint :
    IsTerminal point :=
  IsTerminal.ofUniqueHom
    (fun _ => ContMDiffMap.const default)
    fun _ _ => ContMDiffMap.ext fun _ => Subsingleton.elim _ _

theorem nonempty_prod_embedding :
    Nonempty (ℝ × ℝ ↪ ℝ) := by
  have hle : Cardinal.mk (ℝ × ℝ) ≤ Cardinal.mk ℝ := by
    simp [Cardinal.continuum_mul_self, Cardinal.mk_real, Cardinal.mk_prod]
  rwa [Cardinal.le_def] at hle

def prodInj (A B : SmallSmoothManifoldCat) : A × B → ℝ := fun y =>
  nonempty_prod_embedding.some ((y.1 : A.set).1, (y.2 : B.set).1)

theorem prodInj_injective (A B : SmallSmoothManifoldCat) :
    Function.Injective (prodInj A B) := by
  intro y y' hy
  have hcoords := nonempty_prod_embedding.some.injective hy
  obtain ⟨hleft, hright⟩ := Prod.mk.inj hcoords
  exact Prod.ext (Subtype.val_injective hleft) (Subtype.val_injective hright)

def prodModelEquiv (i j : ℕ) :
    (EuclideanSpace ℝ (Fin i) × EuclideanSpace ℝ (Fin j)) ≃L[ℝ] EuclideanSpace ℝ (Fin (i + j)) :=
  (LinearEquiv.ofFinrankEq _ _
    (by simp)).toContinuousLinearEquiv

abbrev prodObj (A B : SmallSmoothManifoldCat) :
    SmallSmoothManifoldCat :=
  ofEmbedding ((𝓡 A.dim).prod (𝓡 B.dim)) (A.dim + B.dim) (prodModelEquiv _ _)
    (prodInj A B) (prodInj_injective A B)

def prodDiffeo (A B : SmallSmoothManifoldCat) :
    Diffeomorph (𝓡 (A.dim + B.dim)) ((𝓡 A.dim).prod (𝓡 B.dim)) (prodObj A B) (A × B) ∞ :=
  ofEmbedding.diffeo _ _ _ _ _

def prodFan (A B : SmallSmoothManifoldCat) :
    BinaryFan A B :=
  BinaryFan.mk (P := prodObj A B)
    ⟨fun y => (prodDiffeo A B y).1, contMDiff_fst.comp (prodDiffeo A B).contMDiff⟩
    ⟨fun y => (prodDiffeo A B y).2, contMDiff_snd.comp (prodDiffeo A B).contMDiff⟩

def prodFanIsLimit (A B : SmallSmoothManifoldCat) :
    IsLimit (prodFan A B) :=
  BinaryFan.IsLimit.mk _
    (fun {T} u v => ⟨fun y => (prodDiffeo A B).symm (u y, v y),
      (prodDiffeo A B).symm.contMDiff.comp (u.2.prodMk v.2)⟩)
    (fun u v => ContMDiffMap.ext fun y => by
      change ((prodDiffeo A B) ((prodDiffeo A B).symm (u y, v y))).1 = u y
      have hy := (prodDiffeo A B).apply_symm_apply (u y, v y)
      exact congrArg Prod.fst hy)
    (fun u v => ContMDiffMap.ext fun y => by
      change ((prodDiffeo A B) ((prodDiffeo A B).symm (u y, v y))).2 = v y
      have hy := (prodDiffeo A B).apply_symm_apply (u y, v y)
      exact congrArg Prod.snd hy)
    (fun u v w hwu hwv => ContMDiffMap.ext fun y => by
      subst hwu
      subst hwv
      change w y = (prodDiffeo A B).symm ((prodDiffeo A B (w y)).1, (prodDiffeo A B (w y)).2)
      exact ((prodDiffeo A B).symm_apply_apply (w y)).symm)

instance hasTerminal :
    HasTerminal SmallSmoothManifoldCat :=
  isTerminalPoint.hasTerminal

instance hasLimit_pair (A B : SmallSmoothManifoldCat) :
    HasLimit (pair A B) :=
  ⟨⟨⟨prodFan A B, prodFanIsLimit A B⟩⟩⟩

instance hasBinaryProducts :
    HasBinaryProducts SmallSmoothManifoldCat :=
  hasBinaryProducts_of_hasLimit_pair SmallSmoothManifoldCat

instance hasFiniteProducts :
    HasFiniteProducts SmallSmoothManifoldCat := hasFiniteProducts_of_has_binary_and_terminal

end Products

section Subcanonical

open TopologicalSpace

variable {M : SmallSmoothManifoldCat}
variable {N W : SmallSmoothManifoldCat}

theorem contMDiffAt_of_comp_eq {f : N ⟶ M}
    {c : N} (hloc : IsLocalDiffeomorphAt (𝓡 N.dim) (𝓡 M.dim) ∞ f c)
    {t : M → W} (r : N ⟶ W) (hr : ∀ n, t (f n) = r n) :
    ContMDiffAt (𝓡 M.dim) (𝓡 W.dim) ∞ t (f c) := by
  have hU := hloc.localInverse_open_source.mem_nhds hloc.localInverse_mem_source
  refine (r.contMDiff.contMDiffAt.comp _ hloc.localInverse_contMDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [hU] with y hy
  simp only [Function.comp_apply, ← hr, hloc.localInverse_right_inv hy]

theorem contMDiff_of_comp_eq {f : N ⟶ M}
    (hemb : Manifold.IsSmoothOpenEmbedding f) (r : W ⟶ M)
    (l : W → N) (hl : ∀ y, f (l y) = r y) :
    ContMDiff (𝓡 W.dim) (𝓡 N.dim) ∞ l := by
  intro y
  have hdiff := hemb.2 (l y)
  have hry : r y ∈ hdiff.localInverse.source := by
    rw [← hl]
    exact hdiff.localInverse_mem_source
  have hU : r ⁻¹' hdiff.localInverse.source ∈ 𝓝 y :=
    r.contMDiff.continuous.continuousAt.preimage_mem_nhds
      (hdiff.localInverse_open_source.mem_nhds hry)
  have hback := hdiff.localInverse_contMDiffAt
  rw [hl] at hback
  refine (hback.comp y r.contMDiff.contMDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [hU] with u hu
  apply hemb.1.injective
  simp only [Function.comp_apply, hl, hdiff.localInverse_right_inv hu]

def opensPartialDiffeo (V : Opens M) (v : V) :
    PartialDiffeomorph (𝓡 M.dim) (𝓡 M.dim) V M ∞ where
  toPartialEquiv := (V.openPartialHomeomorphSubtypeCoe ⟨v⟩).toPartialEquiv
  open_source := (V.openPartialHomeomorphSubtypeCoe ⟨v⟩).open_source
  open_target := (V.openPartialHomeomorphSubtypeCoe ⟨v⟩).open_target
  contMDiffOn_toFun :=
    contMDiff_subtype_val.contMDiffOn
  contMDiffOn_invFun y hy := by
    have hU := (V.openPartialHomeomorphSubtypeCoe ⟨v⟩).open_target.mem_nhds hy
    refine ContMDiffAt.contMDiffWithinAt ?atPoint
    rewrite [← ContMDiffAt.subtypeVal_comp_iff]
    refine contMDiffAt_id.congr_of_eventuallyEq ?agree
    filter_upwards [hU] with u hu
    exact (V.openPartialHomeomorphSubtypeCoe ⟨v⟩).right_inv hu

theorem isLocalDiffeomorph_subtype_val (V : Opens M) :
    IsLocalDiffeomorph (𝓡 M.dim) (𝓡 M.dim) ∞ (Subtype.val : V → M) := by
  intro v
  refine ⟨opensPartialDiffeo V v, ?_, fun _ _ => rfl⟩
  simp [opensPartialDiffeo]

abbrev subObj (A : SmallSmoothManifoldCat) (V : Opens A) :
    SmallSmoothManifoldCat :=
  ofEmbedding (𝓡 A.dim) A.dim (ContinuousLinearEquiv.refl ℝ _)
    (fun y : V => ((y : A) : A.set).1) (fun _ _ hy => Subtype.ext (Subtype.val_injective hy))

def subDiffeo (A : SmallSmoothManifoldCat) (V : Opens A) :
    Diffeomorph (𝓡 (subObj A V).dim) (𝓡 A.dim) (subObj A V) V ∞ :=
  ofEmbedding.diffeo _ _ _ _ _

def subIncl (A : SmallSmoothManifoldCat) (V : Opens A) :
    subObj A V ⟶ A :=
  ⟨fun y => ((subDiffeo A V y : V) : A), contMDiff_subtype_val.comp (subDiffeo A V).contMDiff⟩

theorem subIncl_isOpenEmbedding (A : SmallSmoothManifoldCat) (V : Opens A) :
    Manifold.IsSmoothOpenEmbedding (subIncl A V) := by
  refine ⟨V.isOpenEmbedding'.comp (subDiffeo A V).toHomeomorph.isOpenEmbedding, fun y => ?_⟩
  have hcoe : IsLocalDiffeomorphAt (𝓡 A.dim) (𝓡 A.dim) ∞ (Subtype.val : V → A)
      (subDiffeo A V y) := isLocalDiffeomorph_subtype_val V _
  exact IsLocalDiffeomorphAt.comp (hf := (subDiffeo A V).isLocalDiffeomorph y) (hg := hcoe)

theorem mem_range_subIncl (A : SmallSmoothManifoldCat) (V : Opens A)
    {y : A} (hy : y ∈ V) :
    y ∈ Set.range (subIncl A V) := by
  refine ⟨(subDiffeo A V).symm ⟨y, hy⟩, ?_⟩
  exact congrArg Subtype.val ((subDiffeo A V).apply_symm_apply ⟨y, hy⟩)

theorem isOpenEmbedding_id (A : SmallSmoothManifoldCat) :
    Manifold.IsSmoothOpenEmbedding (𝟙 A) := by
  refine ⟨IsOpenEmbedding.id, ?_⟩
  exact (Diffeomorph.refl (𝓡 A.dim) A ∞).isLocalDiffeomorph

theorem isOpenEmbedding_comp {f : N ⟶ M}
    {g : W ⟶ N} (houter : Manifold.IsSmoothOpenEmbedding f)
    (hinner : Manifold.IsSmoothOpenEmbedding g) :
    Manifold.IsSmoothOpenEmbedding (g ≫ f) := by
  refine ⟨houter.1.comp hinner.1, fun y => ?_⟩
  exact IsLocalDiffeomorphAt.comp (hf := hinner.2 y) (hg := houter.2 (g y))

def IsLocallyOpen (S : Sieve M) : Prop :=
  ∀ y : M, ∃ (B : SmallSmoothManifoldCat) (i : B ⟶ M), S i ∧
    Manifold.IsSmoothOpenEmbedding i ∧ y ∈ Set.range i

theorem isLocallyOpen_of_mem {B : SmallSmoothManifoldCat}
    {Q : Sieve B}
    (hQ : Q ∈ SmallSmoothManifoldCat.grothendieckTopology B) :
    IsLocallyOpen Q := by
  induction hQ with
  | of X R hR =>
    intro p
    obtain ⟨A, i, hi, hp⟩ := hR.2 p
    exact ⟨A, i, Sieve.le_generate R A i hi, hR.1 i hi, hp⟩
  | top =>
    intro p
    exact ⟨_, 𝟙 _, trivial, isOpenEmbedding_id _, p, rfl⟩
  | pullback X S _ Y f ih =>
    intro y
    obtain ⟨A, g, hgS, hgo, a, ha⟩ := ih (f y)
    let V : Opens Y :=
      { carrier := f ⁻¹' Set.range g
        is_open' := hgo.1.isOpen_range.preimage f.contMDiff.continuous }
    have hV : ∀ w, f (subIncl Y V w) ∈ Set.range g := fun w => (subDiffeo Y V w).2
    have hlift : ∀ w : subObj Y V, ∃ c : A, g c = (subIncl Y V ≫ f) w := fun w => hV w
    choose m hm using hlift
    let l : subObj Y V ⟶ A := (⟨m, contMDiff_of_comp_eq hgo _ m hm⟩ :
      C^∞⟮𝓡 (subObj Y V).dim, subObj Y V; 𝓡 A.dim, A⟯)
    have hl : subIncl Y V ≫ f = l ≫ g := ContMDiffMap.ext fun w => (hm w).symm
    have hy : f y ∈ Set.range g := ⟨a, ha⟩
    refine ⟨_, subIncl Y V, ?_, subIncl_isOpenEmbedding Y V, mem_range_subIncl Y V hy⟩
    change S (subIncl Y V ≫ f)
    rw [hl]
    exact S.downward_closed hgS _
  | transitive X S R _ _ ihS ihR =>
    intro p
    obtain ⟨A, i, hi, hio, a, rfl⟩ := ihS p
    obtain ⟨B, j, hj, hjo, b, rfl⟩ := ihR hi a
    exact ⟨B, j ≫ i, hj, isOpenEmbedding_comp hio hjo, b, rfl⟩

theorem isSheafFor_yoneda (Z : SmallSmoothManifoldCat)
    {B : SmallSmoothManifoldCat} {Q : Sieve B}
    (hQ : IsLocallyOpen Q) :
    Presieve.IsSheafFor (yoneda.obj Z) Q.arrows := by
  intro s hs
  let sec : ∀ {N : SmallSmoothManifoldCat} (f : N ⟶ B), Q f → (N ⟶ Z) := fun f hf => s f hf
  have hpt : ∀ p : B, Q (pt p) := by
    intro p
    obtain ⟨A, i, hi, -, a, rfl⟩ := hQ p
    rw [← pt_comp]
    exact Q.downward_closed hi _
  have hval : ∀ {N} (f : N ⟶ B) (hf : Q f) (b : N),
      sec f hf b = sec (pt (f b)) (hpt _) default := by
    intro N f hf b
    have hcompat := hs (pt b) (𝟙 point) hf (hpt (f b)) (by rw [pt_comp, Category.id_comp])
    exact congrArg (fun φ : point ⟶ Z => φ default) hcompat
  let glue : B → Z := fun p => sec (pt p) (hpt p) default
  have hglue : ContMDiff (𝓡 B.dim) (𝓡 Z.dim) ∞ glue := by
    intro p
    obtain ⟨A, i, hi, hio, a, rfl⟩ := hQ p
    exact contMDiffAt_of_comp_eq (hio.2 a) (sec i hi) (fun b => (hval i hi b).symm)
  refine ⟨⟨glue, hglue⟩, fun A i hi => ContMDiffMap.ext fun b => (hval i hi b).symm, ?_⟩
  intro other hother
  refine ContMDiffMap.ext fun p => ?_
  exact congrArg (fun φ : point ⟶ Z => φ default) (hother (pt p) (hpt p))

instance subcanonical :
    SmallSmoothManifoldCat.grothendieckTopology.Subcanonical :=
  GrothendieckTopology.Subcanonical.of_isSheaf_yoneda_obj _ fun Z _ _ hQ =>
    isSheafFor_yoneda Z (isLocallyOpen_of_mem hQ)

end Subcanonical

def manSite :
    StructuredManifoldSite :=
  StructuredManifoldSite.ofMan

section Plane

def planeInj (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  nonempty_prod_embedding.some (y 0, y 1)

theorem planeInj_injective :
    Function.Injective planeInj := by
  intro a b hab
  have hpair := nonempty_prod_embedding.some.injective hab
  simp only [Prod.mk.injEq] at hpair
  obtain ⟨h0, h1⟩ := hpair
  ext i
  fin_cases i
  · exact h0
  · exact h1

abbrev planeMan :
    SmallSmoothManifoldCat :=
  ofEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 2
    (ContinuousLinearEquiv.refl ℝ _) _ planeInj_injective

def planeDiffeo :
    Diffeomorph (𝓡 2) (𝓡 2) planeMan (EuclideanSpace ℝ (Fin 2)) ∞ :=
  ofEmbedding.diffeo _ _ _ _ _

def planeToPoint :
    planeMan ⟶ point :=
  ContMDiffMap.const default

def planeProdPoint :
    planeMan ≅ planeMan ⨯ point :=
  { hom := prod.lift (𝟙 planeMan) planeToPoint
    inv := prod.fst
    hom_inv_id := prod.lift_fst _ _
    inv_hom_id := prod.hom_ext
      (by
        rw [Category.assoc, prod.lift_fst, Category.id_comp, Category.comp_id])
      (isTerminalPoint.hom_ext _ _) }

theorem manSite_isOpenEmbedding {A B : SmallSmoothManifoldCat}
    (i : A ⟶ B) (hi : Manifold.IsSmoothOpenEmbedding i) :
    StructuredManifoldSite.IsOpenEmbedding
      (S := manSite) i := by
  have hcart : (𝟭 SmallSmoothManifoldCat).IsStronglyCartesian i i :=
    { toIsHomLift := IsHomLift.map (𝟭 _) i
      universal_property' := fun {_} k ψ _ =>
        ⟨k, ⟨IsHomLift.map (𝟭 _) k, IsHomLift.eq_of_isHomLift (𝟭 _) (k ≫ i) ψ⟩,
          fun θ ⟨_, _⟩ => (IsHomLift.eq_of_isHomLift (𝟭 _) k θ).symm⟩ }
  exact ⟨hcart, hi⟩

theorem isSubmersion_planeToPoint :
    StructuredManifoldSite.IsSubmersion
      (S := manSite) 2 planeToPoint := by
  have hone : ∀ X : SmallSmoothManifoldCat,
      StructuredManifoldSite.IsOpenEmbedding (S := manSite) (𝟙 X) := by
    intro X
    exact manSite_isOpenEmbedding _ (isOpenEmbedding_id X)
  refine manSite.topology.superset_covering ?hle
    (manSite.topology.top_mem _)
  intro V k _
  refine ⟨_, k, 𝟙 _, ⟨hone _, planeMan, point, 𝟙 _, planeProdPoint,
    ⟨planeDiffeo⟩, ⟨0, point_isDiffeomorphicEuclidean_zero⟩, hone _,
    isTerminalPoint.hom_ext _ _⟩, Category.comp_id k⟩

def planeOverPoint :
    manSite.FEmb 2 :=
  ⟨⟨Arrow.mk planeToPoint, isSubmersion_planeToPoint,
    ⟨0, point_isDiffeomorphicEuclidean_zero⟩⟩⟩

def xCoord (y : planeOverPoint.redTotal) :
    ℝ :=
  planeDiffeo y 0

theorem exists_mfderiv_xCoord_eq (p : planeMan) (c : ℝ) :
    ∃ v : TangentSpace (𝓡 2) p,
      mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun y : planeMan => planeDiffeo y 0) p v = c := by
  have hdiff : MDifferentiableAt (𝓡 2) (𝓡 2) planeDiffeo p :=
    planeDiffeo.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  let D := (planeDiffeo.isLocalDiffeomorph p).mfderivToContinuousLinearEquiv (by simp)
  let a : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 c
  have ha : mfderiv (𝓡 2) (𝓡 2) planeDiffeo p (D.symm a) = a := D.apply_symm_apply a
  refine ⟨D.symm a, ?_⟩
  change mfderiv (𝓡 2) 𝓘(ℝ, ℝ)
    ((EuclideanSpace.proj (0 : Fin 2) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) ∘ planeDiffeo) p (D.symm a) = c
  rw [((EuclideanSpace.proj (0 : Fin 2)).hasMFDerivAt.comp p hdiff.hasMFDerivAt).mfderiv]
  change (EuclideanSpace.proj (0 : Fin 2) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      (mfderiv (𝓡 2) (𝓡 2) planeDiffeo p (D.symm a)) = c
  rw [ha]
  simp [a]

theorem isHeightFunction_xCoord :
    planeOverPoint.IsHeightFunction xCoord := by
  have hproj : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ) ∞
      (EuclideanSpace.proj (0 : Fin 2) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
    ContinuousLinearMap.contMDiff _
  refine StructuredManifoldSite.FEmb.isHeightFunction_of_mem_nhds
    (hproj.comp planeDiffeo.contMDiff) (Filter.univ_mem' fun r b p _ _ c => ?_)
  obtain ⟨v, hv⟩ := exists_mfderiv_xCoord_eq p c
  refine ⟨v, ?_, hv⟩
  exact Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _

def yAxisCut :
    StructuredManifoldSite.FEmb.Cut planeOverPoint :=
  { lt := xCoord ⁻¹' Iio 0
    eq := xCoord ⁻¹' {0}
    gt := xCoord ⁻¹' Ioi 0
    exists_height :=
      ⟨xCoord, isHeightFunction_xCoord, rfl, rfl, rfl⟩ }

theorem yAxisCut_eq :
    yAxisCut.eq = {y | planeDiffeo y 0 = 0} :=
  rfl

theorem yAxisCut_eq_nontrivial :
    planeDiffeo.symm 0 ∈ yAxisCut.eq ∧ planeDiffeo.symm
      (EuclideanSpace.single 0 1) ∉ yAxisCut.eq := by
  have hzero : planeDiffeo (planeDiffeo.symm 0) 0 = 0 := by
    simp
  have hunit : ¬ planeDiffeo (planeDiffeo.symm (EuclideanSpace.single 0 1)) 0 = 0 := by
    simp
  exact ⟨hzero, hunit⟩

end Plane

section Torus

abbrev R2 :
    Type :=
  EuclideanSpace ℝ (Fin 2)

abbrev Circ :
    Type :=
  Metric.sphere (0 : R2) 1

instance fact_finrank_two :
    Fact (Module.finrank ℝ R2 = 1 + 1) where
  out := by simp

theorem circ_sq (c : Circ) :
    (c : R2) 0 ^ 2 + (c : R2) 1 ^ 2 = 1 := by
  have hn := EuclideanSpace.norm_sq_eq (c : R2)
  rw [norm_eq_of_mem_sphere c, Fin.sum_univ_two] at hn
  simp only [Real.norm_eq_abs, sq_abs, one_pow] at hn
  exact hn.symm

theorem circ_ext {c c' : Circ}
    (h0 : (c : R2) 0 = (c' : R2) 0)
    (h1 : (c : R2) 1 = (c' : R2) 1) :
    c = c' := by
  refine Subtype.ext ?_
  ext j
  fin_cases j
  · exact h0
  · exact h1

def torusInj (w : Circ × Circ) : ℝ :=
  nonempty_prod_embedding.some
    (nonempty_prod_embedding.some ((w.1 : R2) 0, (w.1 : R2) 1),
      nonempty_prod_embedding.some ((w.2 : R2) 0, (w.2 : R2) 1))

theorem torusInj_injective :
    Function.Injective torusInj := by
  intro a b hab
  have hpair := nonempty_prod_embedding.some.injective hab
  simp only [Prod.mk.injEq] at hpair
  obtain ⟨hfst, hsnd⟩ := hpair
  have k := nonempty_prod_embedding.some.injective hfst
  have l := nonempty_prod_embedding.some.injective hsnd
  simp only [Prod.mk.injEq] at k l
  exact Prod.ext (circ_ext k.1 k.2) (circ_ext l.1 l.2)

def torusModelEquiv :
    (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ] R2 :=
  (LinearEquiv.ofFinrankEq _ _
    (by simp)).toContinuousLinearEquiv

abbrev torusMan :
    SmallSmoothManifoldCat :=
  ofEmbedding ((𝓡 1).prod (𝓡 1)) 2
    torusModelEquiv torusInj torusInj_injective

def torusDiffeo :
    Diffeomorph (𝓡 2) ((𝓡 1).prod (𝓡 1)) torusMan (Circ × Circ) ∞ :=
  ofEmbedding.diffeo _ _ _ _ _

theorem torus_chart_target (z : torusMan) :
    (chartAt R2 z).target = univ := by
  have hcirc (c : Circ) : (chartAt (EuclideanSpace ℝ (Fin 1)) c).target = univ :=
    stereographic'_target (-c)
  rw [ofEmbedding.chartAt_eq]
  simp [mfld_simps, prodChartedSpace_chartAt, hcirc]

def torusChartPD (z : torusMan) :
    PartialDiffeomorph (𝓡 2) (𝓡 2) R2 torusMan ∞ :=
  { toPartialEquiv := (chartAt R2 z).symm.toPartialEquiv
    open_source := (chartAt R2 z).open_target
    open_target := (chartAt R2 z).open_source
    contMDiffOn_toFun :=
      contMDiffOn_chart_symm
    contMDiffOn_invFun :=
      contMDiffOn_chart }

def torusChartInv (z : torusMan) :
    planeMan ⟶ torusMan :=
  ⟨fun y => (chartAt R2 z).symm (planeDiffeo y),
    (contMDiffOn_univ.1 (by
      rw [← torus_chart_target z]
      exact contMDiffOn_chart_symm)).comp planeDiffeo.contMDiff⟩

theorem torusChartInv_isOpenEmbedding (z : torusMan) :
    Manifold.IsSmoothOpenEmbedding
      (torusChartInv z) := by
  have hchart := (chartAt R2 z).symm.isOpenEmbedding (by simp [torus_chart_target z])
  refine ⟨hchart.comp planeDiffeo.toHomeomorph.isOpenEmbedding, fun y => ?_⟩
  exact IsLocalDiffeomorphAt.comp (hf := planeDiffeo.isLocalDiffeomorph y)
    (hg := ⟨torusChartPD z, by
      change planeDiffeo y ∈ (chartAt R2 z).target
      rw [torus_chart_target z]
      trivial, fun _ _ => rfl⟩)

def torusToPoint :
    torusMan ⟶ point :=
  ContMDiffMap.const default

theorem isSubmersion_torusToPoint :
    StructuredManifoldSite.IsSubmersion
      (S := manSite) 2 torusToPoint := by
  refine manSite.topology.superset_covering ?hle
    (Precoverage.generate_mem_toGrothendieck (R := Presieve.ofArrows
      (fun _ : torusMan => planeMan) torusChartInv) ⟨?_, ?_⟩)
  · rintro _ _ ⟨_, k, _, ⟨p⟩, rfl⟩
    exact ⟨_, k, torusChartInv p, ⟨manSite_isOpenEmbedding _ (torusChartInv_isOpenEmbedding p),
      planeMan, point, 𝟙 _, planeProdPoint,
      ⟨planeDiffeo⟩, ⟨0, point_isDiffeomorphicEuclidean_zero⟩,
      manSite_isOpenEmbedding _
        (isOpenEmbedding_id _),
      isTerminalPoint.hom_ext _ _⟩, rfl⟩
  · rintro _ _ ⟨p⟩
    exact torusChartInv_isOpenEmbedding p
  · intro p
    refine ⟨planeMan, torusChartInv p, ⟨p⟩, planeDiffeo.symm (chartAt R2 p p), ?_⟩
    change (chartAt R2 p).symm (planeDiffeo (planeDiffeo.symm _)) = p
    rw [Diffeomorph.apply_symm_apply]
    exact (chartAt R2 p).left_inv (mem_chart_source _ p)

def torusOverPoint :
    manSite.FEmb 2 :=
  ⟨⟨Arrow.mk torusToPoint, isSubmersion_torusToPoint,
    ⟨0, point_isDiffeomorphicEuclidean_zero⟩⟩⟩

end Torus

section TorusGrid

def torusCoord (j : Fin 2) (y : torusMan) : ℝ :=
  (((torusDiffeo y).1 : R2) 0 + 3) * ((torusDiffeo y).2 : R2) j

theorem contMDiff_torusCoord (j : Fin 2) :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (torusCoord j) := by
  have hfst : ContDiff ℝ ∞
      (fun w : R2 × R2 => (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ) w.1) :=
    (EuclideanSpace.proj (0 : Fin 2) :
      R2 →L[ℝ] ℝ).contDiff.comp contDiff_fst
  have hsnd : ContDiff ℝ ∞ (fun w : R2 × R2 => (EuclideanSpace.proj j : R2 →L[ℝ] ℝ) w.2) :=
    (EuclideanSpace.proj j :
      R2 →L[ℝ] ℝ).contDiff.comp contDiff_snd
  have hpoly : ContDiff ℝ ∞ (fun w : R2 × R2 =>
      ((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ) w.1 + 3) *
        (EuclideanSpace.proj j : R2 →L[ℝ] ℝ) w.2) :=
    (hfst.add contDiff_const).mul hsnd
  have hincl : ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, R2 × R2) ∞
      (fun c : Circ × Circ => ((c.1 : R2), (c.2 : R2))) :=
    (contMDiff_coe_sphere.comp
      contMDiff_fst).prodMk_space (contMDiff_coe_sphere.comp contMDiff_snd)
  exact hpoly.contMDiff.comp (hincl.comp torusDiffeo.contMDiff)

def rot (s : ℝ) (w : R2) : R2 :=
  WithLp.toLp 2
    ![Real.cos s * w 0 - Real.sin s * w 1, Real.sin s * w 0 + Real.cos s * w 1]

theorem rot_zero' (s : ℝ) (w : R2) :
    rot s w 0 = Real.cos s * w 0 - Real.sin s * w 1 := by
  simp [rot]

theorem rot_one' (s : ℝ) (w : R2) :
    rot s w 1 = Real.sin s * w 0 + Real.cos s * w 1 := by
  simp [rot]

theorem mem_sphere_rot (s : ℝ) (c : Circ) :
    rot s c ∈ Metric.sphere (0 : R2) 1 := by
  have hsum : (Real.cos s * (c : R2) 0 - Real.sin s * (c : R2) 1) ^ 2 +
      (Real.sin s * (c : R2) 0 + Real.cos s * (c : R2) 1) ^ 2 = 1 := by
    linear_combination
      ((c : R2) 0 ^ 2 + (c : R2) 1 ^ 2) * Real.sin_sq_add_cos_sq s + circ_sq c
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq,
    Fin.sum_univ_two]
  simp only [rot_zero', rot_one', Real.norm_eq_abs, sq_abs]
  rw [hsum, Real.sqrt_one]

def rotCirc (s : ℝ) (c : Circ) : Circ :=
  ⟨rot s c, mem_sphere_rot s c⟩

theorem rotCirc_zero (c : Circ) : rotCirc 0 c = c := by
  apply circ_ext
  · simp [rotCirc, rot_zero']
  · simp [rotCirc, rot_one']

theorem contMDiff_rotCirc (c : Circ) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ (fun s => rotCirc s c) := by
  have hrot : ContDiff ℝ ∞ (fun s => rot s c) := by
    rw [contDiff_euclidean]
    rw [Fin.forall_fin_two]
    simp only [rot_zero', rot_one']
    exact ⟨(Real.contDiff_cos.mul contDiff_const).sub (Real.contDiff_sin.mul contDiff_const),
      (Real.contDiff_sin.mul contDiff_const).add (Real.contDiff_cos.mul contDiff_const)⟩
  exact hrot.contMDiff.codRestrict_sphere (fun s => mem_sphere_rot s c)

def curveU (y : torusMan) (s : ℝ) : torusMan :=
  torusDiffeo.symm
    (rotCirc s (torusDiffeo y).1, (torusDiffeo y).2)

def curveW (y : torusMan) (s : ℝ) : torusMan :=
  torusDiffeo.symm
    ((torusDiffeo y).1, rotCirc s (torusDiffeo y).2)

theorem contMDiff_curveU (y : torusMan) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ (curveU y) := by
  have hprod : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) ∞
      (fun s : ℝ => (rotCirc s (torusDiffeo y).1, (torusDiffeo y).2)) :=
    (contMDiff_rotCirc _).prodMk contMDiff_const
  exact torusDiffeo.symm.contMDiff.comp hprod

theorem contMDiff_curveW (y : torusMan) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ (curveW y) := by
  have hprod : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) ∞
      (fun s : ℝ => ((torusDiffeo y).1, rotCirc s (torusDiffeo y).2)) :=
    contMDiff_const.prodMk (contMDiff_rotCirc _)
  exact torusDiffeo.symm.contMDiff.comp hprod

theorem curveU_zero (y : torusMan) :
    curveU y 0 = y := by
  rw [curveU, rotCirc_zero]
  exact torusDiffeo.symm_apply_apply y

theorem curveW_zero (y : torusMan) :
    curveW y 0 = y := by
  rw [curveW, rotCirc_zero]
  exact torusDiffeo.symm_apply_apply y

theorem mfderiv_apply_curve {f : torusMan → ℝ}
    (hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f) {c : ℝ → torusMan}
    (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ c) {y : torusMan}
    (hy : c 0 = y) {m : ℝ}
    (hm : HasDerivAt (f ∘ c) m 0) :
    mfderiv (𝓡 2) 𝓘(ℝ, ℝ) f y
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) c 0 (1 : ℝ)) = m := by
  have hc' : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) c 0 :=
    hc.mdifferentiableAt (by simp)
  have hf' : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) f y :=
    hf.mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp_apply_of_eq 0 hf' hc' hy (1 : ℝ)
  rw [mfderiv_eq_fderiv, hm.hasFDerivAt.fderiv] at hcomp
  refine hcomp.symm.trans ?_
  erw [ContinuousLinearMap.toSpanSingleton_apply]
  exact one_smul ℝ m

def vecU (y : torusMan) :
    TangentSpace (𝓡 2) y :=
  mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (curveU y) 0 (1 : ℝ)

def vecW (y : torusMan) :
    TangentSpace (𝓡 2) y :=
  mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (curveW y) 0 (1 : ℝ)

theorem contMDiff_torusCoord_sub (j : Fin 2) (a : ℝ) :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun y => torusCoord j y - a) :=
  (contMDiff_torusCoord j).sub contMDiff_const

theorem dCoord_vecU (y : torusMan) (j : Fin 2) (a : ℝ) :
    mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun x => torusCoord j x - a) y (vecU y) =
      -((torusDiffeo y).1 : R2) 1 * ((torusDiffeo y).2 : R2) j := by
  refine mfderiv_apply_curve (contMDiff_torusCoord_sub j a)
    (contMDiff_curveU y) (curveU_zero y) ?_
  have hfun : (fun x => torusCoord j x - a) ∘ curveU y = fun s =>
      (Real.cos s * ((torusDiffeo y).1 : R2) 0 -
        Real.sin s * ((torusDiffeo y).1 : R2) 1 + 3) * ((torusDiffeo y).2 : R2) j - a := by
    funext s
    simp [torusCoord, curveU, rot_zero', rotCirc]
  rw [hfun]
  have hcos := (Real.hasDerivAt_cos 0).mul_const (((torusDiffeo y).1 : R2) 0)
  have hsin := (Real.hasDerivAt_sin 0).mul_const (((torusDiffeo y).1 : R2) 1)
  have hall := (((hcos.sub hsin).add_const 3).mul_const
    (((torusDiffeo y).2 : R2) j)).sub_const a
  exact hall.congr_deriv (by simp)

theorem dCoord_vecW_zero (y : torusMan) (a : ℝ) :
    mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun x => torusCoord 0 x - a) y (vecW y) =
      (((torusDiffeo y).1 : R2) 0 + 3) * -((torusDiffeo y).2 : R2) 1 := by
  refine mfderiv_apply_curve (contMDiff_torusCoord_sub 0 a)
    (contMDiff_curveW y) (curveW_zero y) ?_
  have hfun : (fun x => torusCoord 0 x - a) ∘ curveW y = fun s =>
      (((torusDiffeo y).1 : R2) 0 + 3) *
        (Real.cos s * ((torusDiffeo y).2 : R2) 0 -
          Real.sin s * ((torusDiffeo y).2 : R2) 1) - a := by
    funext s
    simp [torusCoord, curveW, rot_zero', rotCirc]
  rw [hfun]
  have hcos := (Real.hasDerivAt_cos 0).mul_const (((torusDiffeo y).2 : R2) 0)
  have hsin := (Real.hasDerivAt_sin 0).mul_const (((torusDiffeo y).2 : R2) 1)
  have hall := ((hcos.sub hsin).const_mul
    (((torusDiffeo y).1 : R2) 0 + 3)).sub_const a
  exact hall.congr_deriv (by simp)

theorem dCoord_vecW_one (y : torusMan) (a : ℝ) :
    mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun x => torusCoord 1 x - a) y (vecW y) =
      (((torusDiffeo y).1 : R2) 0 + 3) * ((torusDiffeo y).2 : R2) 0 := by
  refine mfderiv_apply_curve (contMDiff_torusCoord_sub 1 a)
    (contMDiff_curveW y) (curveW_zero y) ?_
  have hfun : (fun x => torusCoord 1 x - a) ∘ curveW y = fun s =>
      (((torusDiffeo y).1 : R2) 0 + 3) *
        (Real.sin s * ((torusDiffeo y).2 : R2) 0 +
          Real.cos s * ((torusDiffeo y).2 : R2) 1) - a := by
    funext s
    simp [torusCoord, curveW, rot_one', rotCirc]
  rw [hfun]
  have hsin := (Real.hasDerivAt_sin 0).mul_const (((torusDiffeo y).2 : R2) 0)
  have hcos := (Real.hasDerivAt_cos 0).mul_const (((torusDiffeo y).2 : R2) 1)
  have hall := ((hsin.add hcos).const_mul
    (((torusDiffeo y).1 : R2) 0 + 3)).sub_const a
  exact hall.congr_deriv (by simp)

def IsLevel (x : ℝ) : Prop :=
  x = -3 ∨ x = 0 ∨ x = 3

theorem pm_one {x : ℝ} (hx : x ^ 2 = 1) :
    x = 1 ∨ x = -1 := by
  have hmul : (x - 1) * (x + 1) = 0 := by linear_combination hx
  rcases mul_eq_zero.1 hmul with hl | hr
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

theorem arith_one {ρ p q l : ℝ}
    (hρ : ρ = 2 ∨ ρ = 4) (hpq : p ^ 2 + q ^ 2 = 1)
    (hl : IsLevel l) (hp : |ρ * p - l| < 1 / 10) :
    q ≠ 0 := by
  rintro rfl
  have hunit := pm_one (show p ^ 2 = 1 by linarith)
  obtain ⟨hlow, hupp⟩ := abs_lt.1 hp
  rcases hunit with rfl | rfl <;> rcases hρ with rfl | rfl <;>
    rcases hl with rfl | rfl | rfl <;> linarith

theorem arith_two {ρ p q l m : ℝ}
    (hρ : ρ = 2 ∨ ρ = 4) (hpq : p ^ 2 + q ^ 2 = 1)
    (hl : IsLevel l) (hm : IsLevel m)
    (hp : |ρ * p - l| < 1 / 10) (hq : |ρ * q - m| < 1 / 10) :
    False := by
  have hcirc : (ρ * p) ^ 2 + (ρ * q) ^ 2 = ρ ^ 2 := by
    linear_combination ρ ^ 2 * hpq
  generalize ρ * p = x at hcirc hp
  generalize ρ * q = y at hcirc hq
  rw [abs_lt] at hp hq
  obtain ⟨hx, hx'⟩ := hp
  obtain ⟨hy, hy'⟩ := hq
  rcases hρ with rfl | rfl <;> rcases hl with rfl | rfl | rfl <;>
    rcases hm with rfl | rfl | rfl <;> nlinarith

theorem exists_tangent (a : Fin 2 → ℝ) (T : Finset (Fin 2))
    (y : torusMan)
    (hy : ∀ j ∈ T, ∃ l, IsLevel l ∧ |torusCoord j y - l| < 1 / 10)
    (b : Fin 2 → ℝ) :
    ∃ τ : TangentSpace (𝓡 2) y, ∀ j ∈ T,
      mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun x => torusCoord j x - a j) y τ = b j := by
  have hcases : ∀ j : Fin 2, j = 0 ∨ j = 1 :=
    Fin.forall_fin_two.2 ⟨Or.inl rfl, Or.inr rfl⟩
  set p0 := ((torusDiffeo y).1 : R2) 0
  set p1 := ((torusDiffeo y).1 : R2) 1
  set q0 := ((torusDiffeo y).2 : R2) 0
  set q1 := ((torusDiffeo y).2 : R2) 1
  have hp : p0 ^ 2 + p1 ^ 2 = 1 := circ_sq _
  have hq : q0 ^ 2 + q1 ^ 2 = 1 := circ_sq _
  have hpos : 0 < p0 + 3 := by
    nlinarith [sq_nonneg (p0 + 3), sq_nonneg p1]
  have hD0 : ∀ m n : ℝ, mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun x => torusCoord 0 x - a 0) y
      (m • vecU y + n • vecW y) = m * (-p1 * q0) + n * ((p0 + 3) * -q1) := by
    intro m n
    rw [map_add, map_smul, map_smul, dCoord_vecU y 0 (a 0), dCoord_vecW_zero y (a 0)]
    rfl
  have hD1 : ∀ m n : ℝ, mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun x => torusCoord 1 x - a 1) y
      (m • vecU y + n • vecW y) = m * (-p1 * q1) + n * ((p0 + 3) * q0) := by
    intro m n
    rw [map_add, map_smul, map_smul, dCoord_vecU y 1 (a 1), dCoord_vecW_one y (a 1)]
    rfl
  by_cases hp1 : p1 = 0
  swap
  · refine ⟨(-(b 0 * q0 + b 1 * q1) / p1) • vecU y +
      ((b 1 * q0 - b 0 * q1) / (p0 + 3)) • vecW y, fun j _ => ?_⟩
    rcases hcases j with rfl | rfl
    · rw [hD0]
      field_simp
      linear_combination (b 0) * hq
    · rw [hD1]
      field_simp
      linear_combination (b 1) * hq
  have hval0 : torusCoord 0 y = (p0 + 3) * q0 := rfl
  have hval1 : torusCoord 1 y = (p0 + 3) * q1 := rfl
  have hsq : p0 ^ 2 = 1 := by linear_combination hp - p1 * hp1
  have hrad : p0 + 3 = 2 ∨ p0 + 3 = 4 :=
    (pm_one hsq).elim (fun h => Or.inr (by linarith)) (fun h => Or.inl (by linarith))
  by_cases hT0 : 0 ∈ T
  · obtain ⟨l, hl, hyl⟩ := hy 0 hT0
    rw [hval0] at hyl
    have hT1 : 1 ∉ T := by
      intro hmem
      obtain ⟨m, hm, hym⟩ := hy 1 hmem
      rw [hval1] at hym
      exact arith_two hrad hq hl hm hyl hym
    have hq1 : q1 ≠ 0 := arith_one hrad hq hl hyl
    refine ⟨(0 : ℝ) • vecU y + (b 0 / ((p0 + 3) * -q1)) • vecW y, fun j hj => ?_⟩
    rcases hcases j with rfl | rfl
    · rw [hD0]
      field_simp
      ring
    · exact absurd hj hT1
  · by_cases hT1 : 1 ∈ T
    · obtain ⟨m, hm, hym⟩ := hy 1 hT1
      rw [hval1] at hym
      have hq0 : q0 ≠ 0 := arith_one hrad (by linarith) hm hym
      refine ⟨(0 : ℝ) • vecU y + (b 1 / ((p0 + 3) * q0)) • vecW y, fun j hj => ?_⟩
      rcases hcases j with rfl | rfl
      · exact absurd hj hT0
      · rw [hD1]
        field_simp
        ring
    · refine ⟨0, fun j hj => ?_⟩
      rcases hcases j with rfl | rfl
      · exact absurd hj hT0
      · exact absurd hj hT1

theorem isHeightFunction_coord (j : Fin 2) (a : ℝ) (ha : IsLevel a) :
    torusOverPoint.IsHeightFunction (fun y => torusCoord j y - a) := by
  have hball : Metric.ball (0 : ℝ) (1 / 10) ∈ 𝓝 (0 : ℝ) :=
    Metric.ball_mem_nhds 0 (by norm_num)
  refine StructuredManifoldSite.FEmb.isHeightFunction_of_mem_nhds
    (contMDiff_torusCoord_sub j a) (Filter.mem_of_superset hball ?_)
  intro r hr b y _ hy m
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hr
  have hval : torusCoord j y - a = r := hy
  have hclose : |torusCoord j y - a| < 1 / 10 := by
    rw [hval]
    exact hr
  obtain ⟨τ, hτ⟩ := exists_tangent (fun _ => a) {j} y
    (fun k hk => ⟨a, ha, by rw [Finset.mem_singleton.1 hk]; exact hclose⟩) (fun _ => m)
  refine ⟨τ, ?_, hτ j (Finset.mem_singleton_self j)⟩
  exact Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _

theorem mfderiv_pi_apply {κ : Type} [Fintype κ]
    {f : torusMan → (κ → ℝ)}
    (hf : ContMDiff (𝓡 2) 𝓘(ℝ, κ → ℝ) ∞ f)
    (y : torusMan) (τ : TangentSpace (𝓡 2) y) (k : κ) :
    mfderiv (𝓡 2) 𝓘(ℝ, κ → ℝ) f y τ k =
      mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun x => f x k) y τ := by
  have hf' : MDifferentiableAt (𝓡 2) 𝓘(ℝ, κ → ℝ) f y :=
    hf.mdifferentiableAt (by simp)
  have hcomp := (ContinuousLinearMap.proj k :
    (κ → ℝ) →L[ℝ] ℝ).hasMFDerivAt.comp y hf'.hasMFDerivAt
  have hfun : (fun x => f x k) =
      ⇑(ContinuousLinearMap.proj k : (κ → ℝ) →L[ℝ] ℝ) ∘ f := rfl
  rw [hfun, hcomp.mfderiv]
  rfl

theorem isJointHeightFunction_grid (T : Finset (Fin 2))
    (a : Fin 2 → ℝ) (ha : ∀ j, IsLevel (a j)) :
    torusOverPoint.IsJointHeightFunction
      (fun y (k : ↥T) => torusCoord k y - a k) := by
  have hsmooth : ContMDiff (𝓡 2) 𝓘(ℝ, ↥T → ℝ) ∞
      (fun y (k : ↥T) => torusCoord k y - a k) :=
    contMDiff_pi_space.2 fun k => contMDiff_torusCoord_sub k (a k)
  have hball : Metric.ball (0 : ↥T → ℝ) (1 / 10) ∈ 𝓝 (0 : ↥T → ℝ) :=
    Metric.ball_mem_nhds 0 (by norm_num)
  refine ⟨hsmooth, Filter.mem_of_superset hball ?_⟩
  intro r hr b y _ hy m
  rw [Metric.mem_ball, dist_zero_right] at hr
  have hclose : ∀ j ∈ T, ∃ l, IsLevel l ∧ |torusCoord j y - l| < 1 / 10 := by
    intro j hj
    have hval : torusCoord j y - a j = r ⟨j, hj⟩ := congrFun hy ⟨j, hj⟩
    refine ⟨a j, ha j, ?_⟩
    rw [hval, ← Real.norm_eq_abs]
    exact (norm_le_pi_norm r _).trans_lt hr
  obtain ⟨τ, hτ⟩ := exists_tangent a T y hclose
    (fun j => if hj : j ∈ T then m ⟨j, hj⟩ else 0)
  refine ⟨τ, ?_, ?_⟩
  · exact Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _
  · funext k
    exact (mfderiv_pi_apply hsmooth y τ k).trans
      ((hτ k k.2).trans (by rw [dif_pos k.2]))

def lvl (k : Fin 3) : ℝ :=
  3 * ((k : ℕ) : ℝ) - 3

theorem isLevel_lvl (k : Fin 3) :
    IsLevel (lvl k) := by
  unfold IsLevel lvl
  fin_cases k <;> norm_num

def torusCut (j : Fin 2) (k : Fin 3) :
    StructuredManifoldSite.FEmb.Cut torusOverPoint :=
  { lt := (fun y => torusCoord j y - lvl k) ⁻¹' Iio 0
    eq := (fun y => torusCoord j y - lvl k) ⁻¹' {0}
    gt := (fun y => torusCoord j y - lvl k) ⁻¹' Ioi 0
    exists_height :=
      ⟨_, isHeightFunction_coord j (lvl k) (isLevel_lvl k), rfl, rfl, rfl⟩ }

def torusTuple (j : Fin 2) :
    torusOverPoint.CutTuple 2 where
  toFun := torusCut j
  monotone' k l hkl y hy := by
    have hk : torusCoord j y - lvl k ≤ 0 := by
      rcases hy with hlt | heq
      · exact le_of_lt hlt
      · exact le_of_eq heq
    have hlvl : lvl k ≤ lvl l := by
      have hnat : ((k : ℕ) : ℝ) ≤ ((l : ℕ) : ℝ) := Nat.cast_le.2 hkl
      unfold lvl
      linarith
    have hl : torusCoord j y - lvl l ≤ 0 := by linarith
    rcases lt_or_eq_of_le hl with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr heq

def torusGrid :
    StructuredManifoldSite.FEmb.CutGrid torusOverPoint
      (fun _ => ⦋2⦌) where
  tuple j := torusTuple j
  transversal T k :=
    ⟨fun y (j : ↥T) => torusCoord j y - lvl (k j),
      isJointHeightFunction_grid T (fun j => lvl (k j)) (fun _ => isLevel_lvl _),
      fun j => ⟨isHeightFunction_coord j (lvl (k j)) (isLevel_lvl _), rfl, rfl, rfl⟩⟩

end TorusGrid

end QT.Witnesses.Geometry.Manifold.Bordism.Local.Cut
