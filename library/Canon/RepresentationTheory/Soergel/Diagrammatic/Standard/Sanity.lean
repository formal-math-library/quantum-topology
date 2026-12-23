import Canon.RepresentationTheory.Soergel.Diagrammatic.Standard
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.End
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis

universe u u₁ u₂

open Module TensorProduct CategoryTheory CategoryTheory.Limits MonoidalCategory
open CoxeterSystem (braidWord)

namespace CoxeterMatrix

variable {B : Type u} {M : CoxeterMatrix B}

/-- A braid move changes its expression. -/
theorem BraidMove.src_ne_tgt (m : M.BraidMove) : m.src ≠ m.tgt := by
  intro hm
  have hab : braidWord M m.s m.t = braidWord M m.t m.s :=
    List.append_cancel_left (List.append_cancel_right hm)
  obtain ⟨n, hn⟩ : ∃ n, M m.s m.t = n + 1 := ⟨M m.s m.t - 1, by have := m.finite; omega⟩
  simp only [CoxeterSystem.braidWord] at hab
  rw [M.symmetric m.t m.s, hn, CoxeterSystem.alternatingWord_succ,
    CoxeterSystem.alternatingWord_succ] at hab
  have := congrArg List.getLast? hab
  simp at this
  exact m.ne this.symm

/-- An edge of the rex graph `Γ_w` joins two distinct reduced expressions. -/
theorem _root_.CoxeterSystem.RexGraph.word_ne_of_edge {W : Type*} [Group W]
    {cs : CoxeterSystem M W} {w : W} {x y : cs.RexGraph w} (e : x ⟶ y) : x.word ≠ y.word := by
  intro h
  exact BraidMove.src_ne_tgt _ ((Subtype.property e).1.trans (h.trans (Subtype.property e).2.symm))

/-- A braid move preserves the product `x̲`. -/
theorem BraidMove.wordProd_src {W : Type*} [Group W] (cs : CoxeterSystem M W) (m : M.BraidMove) :
    cs.wordProd m.src = cs.wordProd m.tgt := by
  simp only [BraidMove.src, BraidMove.tgt, cs.wordProd_append, cs.wordProd_braidWord_eq m.s m.t]

namespace StandardDiagrammaticCategoryZero

variable {k : Type u₁} [CommRing k] (D : M.StandardDiagrammaticCategoryZero k)

/-- The `2m_st`-valent vertex followed by its upside-down picture is the identity. -/
theorem vertex_hom_vertex (s t : B) (hst : s ≠ t) (hm : M s t ≠ 0) (hm' : M t s ≠ 0) :
    (D.vertex s t hst hm).hom ≫ (D.vertex t s hst.symm hm').hom = 𝟙 _ := by
  rw [D.vertex_symm s t hst hm hm', Iso.hom_inv_id]

/-- Over a nonzero ring, `B_s` is not a zero object (`B_s B_s ≅ 𝟙` and `k ↪ End(𝟙)`). -/
theorem obj_not_isZero [Nontrivial k] (s : B) : ¬ IsZero (D.obj s) := by
  intro hz
  have h1 : 𝟙 (D.obj s ⊗ D.obj s) = 0 := by
    rw [← MonoidalCategory.whiskerLeft_id, hz.eq_of_src (𝟙 _) 0,
      MonoidalPreadditive.whiskerLeft_zero]
  have h2 : 𝟙 (𝟙_ D.C) = 0 := by
    calc 𝟙 (𝟙_ D.C) = (D.cap s).inv ≫ 𝟙 _ ≫ (D.cap s).hom := by simp
      _ = 0 := by rw [h1]; simp
  apply one_ne_zero (α := k)
  apply D.smul_id_injective
  change (1 : k) • 𝟙 (𝟙_ D.C) = (0 : k) • 𝟙 (𝟙_ D.C)
  rw [one_smul, zero_smul, h2]

/-- Rex moves are compatible with concatenation of paths in `Γ_w`. -/
theorem rexMove_comp {W : Type*} [Group W] {cs : CoxeterSystem M W} {w : W}
    {x y z : cs.RexGraph w} (p : Quiver.Path x y) (q : Quiver.Path y z) :
    D.rexMove (p.comp q) = D.rexMove p ≫ D.rexMove q := by
  induction q with
  | nil => simp [rexMove]
  | cons q e ih => simp [rexMove, ih]

/-- Placing the identity in context gives the identity. -/
theorem ctx_id (x w y : List B) : D.ctx x w (𝟙 (D.word y)) = 𝟙 _ := by
  simp only [ctx, whiskerLeft_id, Category.id_comp, Iso.hom_inv_id, id_whiskerRight]

/-- Placing in context is functorial. -/
@[reassoc]
theorem ctx_comp (x w : List B) {y z v : List B} (f : D.word y ⟶ D.word z)
    (g : D.word z ⟶ D.word v) : D.ctx x w (f ≫ g) = D.ctx x w f ≫ D.ctx x w g := by
  simp only [ctx, whiskerLeft_comp, Category.assoc, comp_whiskerRight, whisker_assoc,
    Iso.inv_hom_id_assoc, inv_hom_whiskerRight_assoc]

/-- The rex move of a boring loop is the identity (the vertex (4.4), then its inverse). -/
theorem rexMove_boringLoop {W : Type*} [Group W] {cs : CoxeterSystem M W} {w : W}
    {x y : cs.RexGraph w} (e : x ⟶ y) :
    D.rexMove (CoxeterSystem.RexGraph.boringLoop e) = 𝟙 _ := by
  simp only [CoxeterSystem.RexGraph.boringLoop, rexMove]
  rw [Category.id_comp]
  erw [Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    ← ctx_comp_assoc, D.vertex_symm, Iso.inv_hom_id, ctx_id, Category.id_comp, eqToHom_trans,
    eqToHom_refl]
  · exact (BraidMove.ne _).symm
  · rw [M.symmetric]; exact BraidMove.finite _

/-- Concatenation of words agrees with the one written for the raw generators. -/
theorem wordAppend_eq_wordAppendOf (x y : List B) :
    D.wordAppend x y = StandardGraphs.wordAppendOf D.obj x y := by
  induction x with
  | nil => rfl
  | cons s x ih =>
    simp only [wordAppend, StandardGraphs.wordAppendOf, ih]
    rfl

/-- Placing in context agrees with the one written for the raw generators. -/
theorem ctx_eq_ctxOf (x w : List B) {y z : List B} (g : D.word y ⟶ D.word z) :
    D.ctx x w g = StandardGraphs.ctxOf D.obj x w g := by
  simp only [ctx, StandardGraphs.ctxOf, wordAppend_eq_wordAppendOf]
  rfl

/-- The rex move of a path agrees with the one written for the raw generators, so that the field
`zamolodchikov` speaks of `rexMove`. -/
theorem rexMove_eq_rexMoveOf {W : Type*} [Group W] {cs : CoxeterSystem M W} {w : W}
    {x y : cs.RexGraph w} (p : Quiver.Path x y) :
    D.rexMove p = StandardGraphs.rexMoveOf D.obj D.vertex p := by
  induction p with
  | nil => rfl
  | cons p e ih =>
    simp only [rexMove, StandardGraphs.rexMoveOf, ih, ctx, StandardGraphs.ctxOf,
      wordAppend_eq_wordAppendOf]
    rfl

/-- (4.5)–(4.9): in `Γ_w`, `w` in a finite parabolic subgroup `W_{s,t,u}`, two paths with the
same ends give the same `rexMove`. -/
theorem rexMove_eq_of_finite_parabolic (s t u : B)
    (hfin : Finite (Subgroup.closure {M.simple s, M.simple t, M.simple u} : Subgroup M.Group))
    {w : M.Group} (hw : w ∈ Subgroup.closure {M.simple s, M.simple t, M.simple u})
    {x y : M.toCoxeterSystem.RexGraph w} (p q : Quiver.Path x y) : D.rexMove p = D.rexMove q := by
  rw [rexMove_eq_rexMoveOf, rexMove_eq_rexMoveOf]
  exact D.zamolodchikov s t u hfin hw p q

/-- A cup followed by a cap (a circle) is the identity of `𝟙`. -/
theorem cupOf_capOf (s : B) :
    StandardGraphs.cupOf D.obj D.cap s ≫ StandardGraphs.capOf D.obj D.cap s = 𝟙 _ := by
  show ((D.cap s).inv ≫ D.obj s ◁ (ρ_ (D.obj s)).inv) ≫ D.obj s ◁ (ρ_ (D.obj s)).hom ≫
    (D.cap s).hom = 𝟙 (𝟙_ D.C)
  rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
    MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.inv_hom_id]

/-- Every rex move is a standard graph. -/
theorem isStandardGraph_rexMoveOf {W : Type*} [Group W] {cs : CoxeterSystem M W} {w : W}
    {x y : cs.RexGraph w} (p : Quiver.Path x y) :
    StandardGraphs.IsStandardGraph D.obj D.cap D.vertex
      (StandardGraphs.rexMoveOf D.obj D.vertex p) := by
  induction p with
  | nil => exact StandardGraphs.IsStandardGraph.reindex rfl
  | cons p e ih =>
    exact .comp ih (.comp (.reindex (Subtype.property e).1.symm)
      (.comp (.vertexCtx _ _ _ _ _ _) (.reindex (Subtype.property e).2)))

/-- The rotation by one strand of the `2m_st`-valent vertex is an isomorphism. -/
theorem isIso_rotateOf_vertex (s t : B) (hst : s ≠ t) (hm : M s t ≠ 0) (hm' : M t s ≠ 0)
    (a d : B) (b c : List B) (hb : braidWord M s t = a :: b) (hc : braidWord M t s = c ++ [d])
    (hb' : b ++ [d] = braidWord M t s) (hc' : braidWord M s t = a :: c) :
    IsIso (StandardGraphs.rotateOf D.obj D.cap a d b c (eqToHom (congrArg
      (StandardGraphs.wordOf D.obj) hb.symm) ≫ (D.vertex s t hst hm).hom ≫
        eqToHom (congrArg (StandardGraphs.wordOf D.obj) hc))) := by
  rw [D.vertex_cyclic s t hst hm hm' a d b c hb hc hb' hc']
  exact (eqToIso (congrArg (StandardGraphs.wordOf D.obj) hb') ≪≫ D.vertex t s hst.symm hm' ≪≫
    eqToIso (congrArg (StandardGraphs.wordOf D.obj) hc')).isIso_hom

end StandardDiagrammaticCategoryZero

/-- In `D_0^std` every endomorphism of `𝟙` is a `k`-linear combination of closed standard
graphs. -/
theorem StandardGraphCategoryZero.mem_span_end_unit {k : Type u₁} [CommRing k]
    (D : M.StandardGraphCategoryZero k) (f : StandardGraphs.wordOf D.obj [] ⟶
      StandardGraphs.wordOf D.obj []) :
    f ∈ Submodule.span k {g | StandardGraphs.IsStandardGraph D.obj D.cap D.vertex g} := by
  rw [D.span_standardGraph]
  exact Submodule.mem_top

/-- A boring loop consists of two edges. -/
theorem _root_.CoxeterSystem.RexGraph.length_boringLoop {W : Type*} [Group W]
    {cs : CoxeterSystem M W} {w : W} {x y : cs.RexGraph w} (e : x ⟶ y) :
    (CoxeterSystem.RexGraph.boringLoop e).length = 2 := rfl

namespace Realization

variable {k : Type u₁} {h : Type u₂} [CommRing k] [AddCommGroup h] [Module k h]
  [Module.Free k h] [Module.Finite k h] (P : M.Realization k h) {W : Type*} [Group W]
  (cs : CoxeterSystem M W)

local notation "𝓡" => SymmetricAlgebra k (Dual k h)
local notation "𝓠" => FractionRing (SymmetricAlgebra k (Dual k h))

theorem StandardDiagrammaticCategory.polyAction_simple_root (s : B) :
    P.polyAction cs (cs.simple s) (SymmetricAlgebra.ι k _ (P.root s)) =
      -SymmetricAlgebra.ι k _ (P.root s) := by
  rw [polyAction, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply, ← map_neg]
  congr 1
  ext v
  simp [CoxeterSystem.inv_simple, Module.preReflection_apply, P.root_coroot]
  ring

/-- In `D^std`, `α_s` left of an `s`-line equals `-α_s` right of it. -/
theorem StandardDiagrammaticCategory.slide_root (D : P.StandardDiagrammaticCategory cs) (s : B) :
    (λ_ _).inv ≫ (D.box (SymmetricAlgebra.ι k _ (P.root s)) : 𝟙_ D.C ⟶ 𝟙_ D.C) ▷ D.obj s ≫
        (λ_ _).hom =
      (ρ_ _).inv ≫ D.obj s ◁ (D.box (-SymmetricAlgebra.ι k _ (P.root s)) : 𝟙_ D.C ⟶ 𝟙_ D.C) ≫
        (ρ_ _).hom := by
  rw [D.slide, StandardDiagrammaticCategory.polyAction_simple_root]

/-- In `D^std`, the `s`-invariant `α_s²` slides through an `s`-line unchanged. -/
theorem StandardDiagrammaticCategory.slide_root_sq (D : P.StandardDiagrammaticCategory cs)
    (s : B) : (λ_ _).inv ≫ (D.box (SymmetricAlgebra.ι k _ (P.root s) *
        SymmetricAlgebra.ι k _ (P.root s)) : 𝟙_ D.C ⟶ 𝟙_ D.C) ▷ D.obj s ≫ (λ_ _).hom =
      (ρ_ _).inv ≫ D.obj s ◁ (D.box (SymmetricAlgebra.ι k _ (P.root s) *
        SymmetricAlgebra.ι k _ (P.root s)) : 𝟙_ D.C ⟶ 𝟙_ D.C) ≫ (ρ_ _).hom := by
  rw [D.slide, map_mul, StandardDiagrammaticCategory.polyAction_simple_root, neg_mul_neg]

section StandardFunctor

variable {P cs} {D : P.StandardDiagrammaticCategory cs} (F : P.StandardFunctor D)

/-- `F^std` sends `α_s` right of an `s`-line to multiplication by `s(α_s) = -α_s`. -/
theorem StandardFunctor.coeff_ctx_root (s : B) :
    D.coeff F.functor F.objIso (D.ctx [s] [] (y := []) (z := [])
      (D.box (SymmetricAlgebra.ι k _ (P.root s)))) = -SymmetricAlgebra.ι k _ (P.root s) := by
  erw [F.coeff_ctx]
  erw [F.coeff_box, cs.wordProd_singleton]
  exact StandardDiagrammaticCategory.polyAction_simple_root P cs s

/-- `F^std` sends a `2m_st`-valent vertex in any context (an edge of a rex move) to the map
sending the 1-tensor to the 1-tensor. -/
theorem StandardFunctor.coeff_ctx_vertex (x w : List B) (s t : B) (hst : s ≠ t) (hm : M s t ≠ 0) :
    D.coeff F.functor F.objIso (D.ctx x w (y := braidWord M s t) (z := braidWord M t s)
      (D.vertex s t hst hm).hom) = 1 := by
  erw [F.coeff_ctx]
  erw [F.coeff_vertex]
  exact map_one _

end StandardFunctor

section Localized

variable {P cs}

/-- In `D_Q`, `α_s⁻¹` times the barbell is the identity. -/
theorem LocalizedDiagrammaticCategory.boxQ_inverse_comp_barbell
    (DQ : P.LocalizedDiagrammaticCategory cs) (s : B)
    (hα : IsUnit (algebraMap 𝓡 𝓠 (SymmetricAlgebra.ι k _ (P.root s)))) :
    (DQ.boxQ (Ring.inverse (algebraMap 𝓡 𝓠 (SymmetricAlgebra.ι k _ (P.root s)))) :
      𝟙_ DQ.C ⟶ 𝟙_ DQ.C) ≫ DQ.gens.startDot s ≫ DQ.gens.endDot s = 𝟙 _ := by
  rw [DQ.barbell, ← DQ.boxQ_algebraMap, ← End.mul_def, ← map_mul, Ring.mul_inverse_cancel _ hα,
    map_one, End.one_def]

/-- `F_Q` sends the barbell to left multiplication by `α_s`. -/
theorem LocalizedFunctor.map_barbell {D : P.DiagrammaticHeckeModel cs}
    {DQ : P.LocalizedDiagrammaticCategory cs} {F : D.C ⥤ ModuleCat.{max u₁ u₂} (𝓡 ⊗[k] 𝓡)}
    (FQ : LocalizedFunctor DQ F) (s : B) :
    FQ.functor.map (DQ.gens.startDot s ≫ DQ.gens.endDot s) =
      (algebraMap 𝓡 𝓠 (SymmetricAlgebra.ι k _ (P.root s)) ⊗ₜ[k] (1 : 𝓠)) • 𝟙 _ := by
  rw [DQ.barbell, ← DQ.boxQ_algebraMap, FQ.map_boxQ]

/-- Under `F_Q`, `Q`-boxes compose as left multiplication by the product in `Q`. -/
theorem LocalizedFunctor.map_boxQ_comp {D : P.DiagrammaticHeckeModel cs}
    {DQ : P.LocalizedDiagrammaticCategory cs} {F : D.C ⥤ ModuleCat.{max u₁ u₂} (𝓡 ⊗[k] 𝓡)}
    (FQ : LocalizedFunctor DQ F) (q q' : 𝓠) :
    FQ.functor.map ((DQ.boxQ q : 𝟙_ DQ.C ⟶ 𝟙_ DQ.C) ≫ (DQ.boxQ q' : 𝟙_ DQ.C ⟶ 𝟙_ DQ.C)) =
      ((q' * q) ⊗ₜ[k] (1 : 𝓠)) • 𝟙 _ := by
  rw [← End.mul_def, ← map_mul, FQ.map_boxQ]

namespace LocalizedDiagrammaticCategory

variable (DQ : P.LocalizedDiagrammaticCategory cs)

/-- The idempotent onto the `Q`-summand of `B_s` is idempotent (`α_s⁻¹` times the barbell
is the identity). -/
theorem idem_false_idem (s : B)
    (hα : IsUnit (algebraMap 𝓡 𝓠 (SymmetricAlgebra.ι k _ (P.root s)))) :
    DQ.idem s false ≫ DQ.idem s false = DQ.idem s false := by
  simp only [idem, cond_false, Category.assoc]
  rw [← Category.assoc (DQ.gens.startDot s), DQ.barbell, ← DQ.boxQ_algebraMap]
  conv_lhs => rw [← Category.assoc (DQ.boxQ _ : 𝟙_ DQ.C ⟶ 𝟙_ DQ.C),
    ← Category.assoc (DQ.boxQ _ ≫ _ : 𝟙_ DQ.C ⟶ 𝟙_ DQ.C)]
  rw [← End.mul_def, ← End.mul_def, ← map_mul, ← map_mul, ← mul_assoc,
    Ring.inverse_mul_cancel _ hα, one_mul]

/-- The localization matrix of the zero map is zero. -/
theorem localizationMatrix_zero (x x' : List B) :
    DQ.localizationMatrix (0 : DQ.word x ⟶ DQ.word x') = 0 :=
  Matrix.ext fun e e' ↦ by
    show DQ.idemWord x e ≫ 0 ≫ DQ.idemWord x' e' = 0
    rw [Limits.zero_comp, Limits.comp_zero]

/-- The localization matrix is additive in the morphism. -/
theorem localizationMatrix_add {x x' : List B} (φ ψ : DQ.word x ⟶ DQ.word x') :
    DQ.localizationMatrix (φ + ψ) = DQ.localizationMatrix φ + DQ.localizationMatrix ψ :=
  Matrix.ext fun e e' ↦ by
    show DQ.idemWord x e ≫ (φ + ψ) ≫ DQ.idemWord x' e' =
      DQ.idemWord x e ≫ φ ≫ DQ.idemWord x' e' + DQ.idemWord x e ≫ ψ ≫ DQ.idemWord x' e'
    rw [Preadditive.add_comp, Preadditive.comp_add]

end LocalizedDiagrammaticCategory

end Localized

section VanishingIdeal

/-- `X_w` is not everything: the identity of `R_w` (for `Φ` the identity, `A = R`) is not in it. -/
theorem id_standardBimodule_not_mem_vanishingIdeal [Nontrivial 𝓡] (w : W) :
    𝟙 (ModuleCat.of (𝓡 ⊗[k] 𝓡) (P.StandardBimodule cs w)) ∉
      P.vanishingIdeal cs (A := 𝓡) (𝟭 _) w _ _ := by
  intro hφ
  have := hφ (1 : 𝓡) (fun g ↦ by
    change Algebra.TensorProduct.productMap (AlgHom.id k 𝓡) (P.polyAction cs w)
        ((1 : 𝓡) ⊗ₜ[k] algebraMap 𝓡 𝓡 g) * 1 =
      Algebra.TensorProduct.productMap (AlgHom.id k 𝓡) (P.polyAction cs w)
        (algebraMap 𝓡 𝓡 (P.polyAction cs w g) ⊗ₜ[k] (1 : 𝓡)) * 1
    rw [Algebra.TensorProduct.productMap_apply_tmul, Algebra.TensorProduct.productMap_apply_tmul]
    simp)
  exact one_ne_zero (α := 𝓡) this

/-- Every map out of an object whose image has no `Q_w`-part lies in `X_w`. -/
theorem mem_vanishingIdeal_of_standardPart_eq_zero {A : Type*} [CommRing A] [Algebra k A]
    [Algebra 𝓡 A] {C : Type*} [Category C] (Φ : C ⥤ ModuleCat.{u₂} (A ⊗[k] A)) (w : W)
    {X Y : C} (φ : X ⟶ Y) (hX : ∀ n : Φ.obj X, (∀ g : 𝓡, ((1 : A) ⊗ₜ[k] algebraMap 𝓡 A g) • n =
      (algebraMap 𝓡 A (P.polyAction cs w g) ⊗ₜ[k] (1 : A)) • n) → n = 0) :
    φ ∈ P.vanishingIdeal cs Φ w X Y := by
  intro n hn
  rw [hX n hn, map_zero]

end VanishingIdeal

end Realization

end CoxeterMatrix

noncomputable section

namespace CoxeterMatrix.StandardWitness

/-- The Coxeter system of `A₂` (`W = S₃`). -/
abbrev cs₂ : CoxeterSystem (CoxeterMatrix.A 2) (CoxeterMatrix.A 2).Group :=
  (CoxeterMatrix.A 2).toCoxeterSystem

theorem toPerm_liftable :
    (CoxeterMatrix.A 2).IsLiftable ![Equiv.swap (0 : Fin 3) 1, Equiv.swap 1 2] := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

/-- `S₃` on `Fin 3`: `s ↦ (0 1)`, `t ↦ (1 2)`. -/
def toPerm : (CoxeterMatrix.A 2).Group →* Equiv.Perm (Fin 3) :=
  cs₂.lift ⟨![Equiv.swap 0 1, Equiv.swap 1 2], toPerm_liftable⟩

theorem isReduced_sts : cs₂.IsReduced [0, 1, 0] := by
  unfold CoxeterSystem.IsReduced
  have hle := cs₂.length_wordProd_le [0, 1, 0]
  have h2 : cs₂.length (cs₂.simple 1 * cs₂.simple 0) % 2 = 0 := by
    rw [cs₂.length_mul_mod_two, cs₂.length_simple, cs₂.length_simple]
  have hpar : cs₂.length (cs₂.wordProd [0, 1, 0]) % 2 = 1 := by
    simp only [CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_nil, mul_one]
    rw [cs₂.length_mul_mod_two, cs₂.length_simple, Nat.add_mod, h2]
  have hne : cs₂.length (cs₂.wordProd [0, 1, 0]) ≠ 1 := by
    intro h1
    obtain ⟨i, hi⟩ := cs₂.length_eq_one_iff.mp h1
    have := congrArg toPerm hi
    simp only [toPerm, CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_nil, mul_one,
      map_mul] at this
    fin_cases i <;> revert this <;> decide
  simp only [List.length_cons, List.length_nil] at hle ⊢
  omega

theorem preReflection_mul_self {x : ℚ} {f : Dual ℚ ℚ} (hf : f x = 2) :
    preReflection x f * preReflection x f = 1 :=
  LinearMap.ext fun v ↦ involutive_preReflection hf v

theorem isUnit_tmul {S : Type*} [CommRing S] [Algebra ℚ S] {a b : S} (ha : IsUnit a)
    (hb : IsUnit b) : IsUnit (a ⊗ₜ[ℚ] b) := by
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨v, rfl⟩ := hb
  exact ⟨⟨u ⊗ₜ v, ↑u⁻¹ ⊗ₜ ↑v⁻¹, by simp [Algebra.TensorProduct.one_def],
    by simp [Algebra.TensorProduct.one_def]⟩, rfl⟩

section BaseChange

variable {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)

/-- `b ⊗ n` in `B ⊗_A N` for a `B`-module `N`. -/
def bt (N : ModuleCat.{0} B) (b : B) (n : N) :
    (ModuleCat.extendScalars f).obj ((ModuleCat.restrictScalars f).obj N) :=
  letI : Module A B := Module.compHom B f
  b ⊗ₜ[A] (show (ModuleCat.restrictScalars f).obj N from n)

theorem bt_smul (N : ModuleCat.{0} B) (c : B) (a : A) (m : N) :
    bt f N c (f a • m) = bt f N (c * f a) m := by
  let _ : Module A B := Module.compHom B f
  rw [mul_comm]
  exact (TensorProduct.smul_tmul (R := A) a c
    (show (ModuleCat.restrictScalars f).obj N from m)).symm

theorem bt_eq (hf : ∀ b : B, ∃ r s : A, IsUnit (f s) ∧ b * f s = f r)
    (N : ModuleCat.{0} B) (b : B) (n : N) : bt f N b n = bt f N 1 (b • n) := by
  obtain ⟨r, s, hu, h⟩ := hf b
  set u : B := ((hu.unit⁻¹ : Bˣ) : B)
  have hsu : f s * u = 1 := by rw [← IsUnit.unit_spec hu]; exact Units.mul_inv _
  calc bt f N b n = bt f N b (f s • u • n) := by rw [smul_smul, hsu, one_smul]
    _ = bt f N (1 * f r) (u • n) := by rw [bt_smul, h, one_mul]
    _ = bt f N 1 (b • n) := by
        rw [← bt_smul, ← h, smul_smul, mul_assoc, hsu, mul_one]

theorem smul_bt (N : ModuleCat.{0} B) (b c : B) (n : N) : b • bt f N c n = bt f N (b * c) n :=
  ModuleCat.ExtendScalars.smul_tmul f b c (show (ModuleCat.restrictScalars f).obj N from n)

theorem isIso_counit (hf : ∀ b : B, ∃ r s : A, IsUnit (f s) ∧ b * f s = f r)
    (N : ModuleCat.{0} B) : IsIso ((ModuleCat.extendRestrictScalarsAdj f).counit.app N) := by
  let g : N →ₗ[B] (ModuleCat.extendScalars f).obj ((ModuleCat.restrictScalars f).obj N) :=
    { toFun := fun n ↦ bt f N 1 n
      map_add' := fun n n' ↦ TensorProduct.tmul_add _ _ _
      map_smul' := fun b n ↦ by
        rw [RingHom.id_apply, smul_bt, mul_one]; exact (bt_eq f hf N b n).symm }
  refine ⟨⟨ModuleCat.ofHom (X := N)
    (Y := (ModuleCat.extendScalars f).obj ((ModuleCat.restrictScalars f).obj N)) g, ?_, ?_⟩⟩
  · ext z
    induction z using TensorProduct.induction_on with
    | zero => exact (map_zero _).trans (map_zero _).symm
    | tmul b n =>
      change bt f N 1 (((ModuleCat.extendRestrictScalarsAdj f).counit.app N).hom (bt f N b n)) =
        bt f N b n
      rw [bt_eq f hf N b n]
      congr 1
      exact ModuleCat.ExtendRestrictScalarsAdj.Counit.map_apply_one_tmul f _
    | add x y hx hy =>
      exact (map_add _ x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add _ x y).symm)
  · ext n
    exact ModuleCat.ExtendRestrictScalarsAdj.Counit.map_apply_one_tmul f n

end BaseChange

section TwLin

variable {k : Type u} [CommRing k] {A : Type u} [CommRing A] [Algebra k A] {W : Type u} [Group W]

/-- The morphisms `x → y`: `A` if `x = y`, `0` otherwise. -/
def homSub (k A : Type u) [CommRing k] [CommRing A] [Algebra k A] {W : Type u} (x y : W) :
    Submodule k A where
  carrier := {a | x ≠ y → a = 0}
  add_mem' ha hb h := by rw [ha h, hb h, add_zero]
  zero_mem' _ := rfl
  smul_mem' c a ha h := by rw [ha h, smul_zero]

/-- The twisted linearization of `W` acting on `A` through `act`: objects are elements of `W`. -/
@[ext]
structure TwLin (act : W →* (A →ₐ[k] A)) where
  /-- The group element. -/
  as : W

variable {act : W →* (A →ₐ[k] A)}

instance : Category (TwLin act) where
  Hom X Y := homSub k A X.as Y.as
  id X := ⟨1, fun h ↦ (h rfl).elim⟩
  comp {X Y Z} f g := ⟨f.1 * g.1, fun h ↦ by
    by_cases hxy : X.as = Y.as
    · simp [g.2 (hxy ▸ h)]
    · simp [f.2 hxy]⟩
  id_comp _ := by apply Subtype.ext; exact one_mul _
  comp_id _ := by apply Subtype.ext; exact mul_one _
  assoc _ _ _ := by apply Subtype.ext; exact mul_assoc _ _ _

namespace TwLin

/-- The value `f ∈ A` of a morphism. -/
def v {X Y : TwLin act} (f : X ⟶ Y) : A := (show homSub k A X.as Y.as from f).1

theorem v_supp {X Y : TwLin act} (f : X ⟶ Y) (h : X.as ≠ Y.as) : v f = 0 :=
  (show homSub k A X.as Y.as from f).2 h

theorem hom_ext {X Y : TwLin act} {f g : X ⟶ Y} (h : (v f) = (v g)) : f = g := Subtype.ext h

@[simp] theorem id_val (X : TwLin act) : v (𝟙 X : X ⟶ X) = 1 := rfl

@[simp] theorem comp_val {X Y Z : TwLin act} (f : X ⟶ Y) (g : Y ⟶ Z) :
    v (f ≫ g) = (v f) * (v g) := rfl

/-- The identity-valued isomorphism between equal group elements. -/
def isoOfEq {X Y : TwLin act} (h : X.as = Y.as) : X ≅ Y where
  hom := ⟨1, fun h' ↦ (h' h).elim⟩
  inv := ⟨1, fun h' ↦ (h' h.symm).elim⟩
  hom_inv_id := hom_ext (mul_one 1)
  inv_hom_id := hom_ext (mul_one 1)

@[simp] theorem isoOfEq_hom_val {X Y : TwLin act} (h : X.as = Y.as) :
    (isoOfEq h).hom.1 = 1 := rfl

@[simp] theorem isoOfEq_inv_val {X Y : TwLin act} (h : X.as = Y.as) :
    (isoOfEq h).inv.1 = 1 := rfl

/-- The tensor product of morphisms `f ⊗ g = f · x(g)`. -/
def tensorHom' {X₁ Y₁ X₂ Y₂ : TwLin act} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (⟨X₁.as * X₂.as⟩ : TwLin act) ⟶ ⟨Y₁.as * Y₂.as⟩ :=
  ⟨(v f) * act X₁.as (v g), fun h ↦ by
    by_cases h₁ : X₁.as = Y₁.as
    · have h₂ : X₂.as ≠ Y₂.as := fun h₂ ↦ h (by rw [h₁, h₂])
      rw [v_supp g h₂, map_zero, mul_zero]
    · rw [v_supp f h₁, zero_mul]⟩

instance : MonoidalCategory (TwLin act) where
  tensorObj X Y := ⟨X.as * Y.as⟩
  whiskerLeft X {Y₁ Y₂} g := ⟨act X.as (v g), fun h ↦ by
    rw [v_supp g (fun h' ↦ h (by rw [h'])), map_zero]⟩
  whiskerRight {X₁ X₂} f Y := ⟨(v f), fun h ↦ v_supp f (fun h' ↦ h (by rw [h']))⟩
  tensorHom f g := tensorHom' f g
  tensorUnit := ⟨1⟩
  associator X Y Z := isoOfEq (mul_assoc _ _ _)
  leftUnitor X := isoOfEq (one_mul _)
  rightUnitor X := isoOfEq (mul_one _)
  tensorHom_def {X₁ Y₁ X₂ Y₂} f g := hom_ext (by
    show (v f) * act X₁.as (v g) = (v f) * act Y₁.as (v g)
    by_cases h₁ : X₁.as = Y₁.as
    · rw [h₁]
    · rw [v_supp f h₁, zero_mul, zero_mul])
  id_tensorHom_id X Y := hom_ext (by
    show (1 : A) * act X.as 1 = 1
    rw [map_one, one_mul])
  tensorHom_comp_tensorHom {X₁ Y₁ Z₁ X₂ Y₂ Z₂} f₁ f₂ g₁ g₂ := hom_ext (by
    show v f₁ * act X₁.as (v f₂) * (v g₁ * act Y₁.as (v g₂)) =
      v f₁ * v g₁ * act X₁.as (v f₂ * v g₂)
    by_cases h₁ : X₁.as = Y₁.as
    · rw [h₁, map_mul]; ring
    · rw [v_supp f₁ h₁]; ring)
  whiskerLeft_id X Y := hom_ext (map_one (act X.as))
  id_whiskerRight X Y := hom_ext rfl
  associator_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ := hom_ext (by
    show (v f₁) * act X₁.as (v f₂) * act (X₁.as * X₂.as) (v f₃) * 1 =
      1 * (v f₁ * act X₁.as (v f₂ * act X₂.as (v f₃)))
    rw [map_mul, AlgHom.mul_apply, map_mul]; ring)
  leftUnitor_naturality {X Y} f := hom_ext (by
    show act 1 (v f) * 1 = 1 * (v f)
    rw [map_one, AlgHom.one_apply, mul_one, one_mul])
  rightUnitor_naturality {X Y} f := hom_ext (by
    show (v f) * 1 = 1 * (v f)
    rw [mul_one, one_mul])
  pentagon W X Y Z := hom_ext (by
    show (1 : A) * (1 * act W.as 1) = 1 * 1
    rw [map_one, mul_one, mul_one])
  triangle X Y := hom_ext (by
    show 1 * act X.as 1 = 1
    rw [map_one, mul_one])

@[simp] theorem tensorObj_as (X Y : TwLin act) : (X ⊗ Y).as = X.as * Y.as := rfl

@[simp] theorem tensorUnit_as : (𝟙_ (TwLin act)).as = 1 := rfl

@[simp] theorem whiskerLeft_val (X : TwLin act) {Y Z : TwLin act} (g : Y ⟶ Z) :
    v (X ◁ g) = act X.as (v g) := rfl

@[simp] theorem whiskerRight_val {X Y : TwLin act} (f : X ⟶ Y) (Z : TwLin act) :
    v (f ▷ Z) = (v f) := rfl

@[simp] theorem tensorHom_val {X₁ Y₁ X₂ Y₂ : TwLin act} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    v (f ⊗ₘ g) = (v f) * act X₁.as (v g) := rfl

@[simp] theorem associator_hom_val (X Y Z : TwLin act) : (α_ X Y Z).hom.1 = 1 := rfl

@[simp] theorem associator_inv_val (X Y Z : TwLin act) : (α_ X Y Z).inv.1 = 1 := rfl

@[simp] theorem leftUnitor_hom_val (X : TwLin act) : (λ_ X).hom.1 = 1 := rfl

@[simp] theorem leftUnitor_inv_val (X : TwLin act) : (λ_ X).inv.1 = 1 := rfl

@[simp] theorem rightUnitor_hom_val (X : TwLin act) : (ρ_ X).hom.1 = 1 := rfl

@[simp] theorem rightUnitor_inv_val (X : TwLin act) : (ρ_ X).inv.1 = 1 := rfl

instance : Preadditive (TwLin act) where
  homGroup X Y := inferInstanceAs (AddCommGroup (homSub k A X.as Y.as))
  add_comp _ _ _ _ _ _ := Subtype.ext (add_mul _ _ _)
  comp_add _ _ _ _ _ _ := Subtype.ext (mul_add _ _ _)

@[simp] theorem add_val {X Y : TwLin act} (f g : X ⟶ Y) : v (f + g) = (v f) + (v g) := rfl

@[simp] theorem zero_val {X Y : TwLin act} : v (0 : X ⟶ Y) = 0 := rfl

instance : Linear k (TwLin act) where
  homModule X Y := inferInstanceAs (Module k (homSub k A X.as Y.as))
  smul_comp _ _ _ c f g := Subtype.ext (smul_mul_assoc c (v f) (v g))
  comp_smul _ _ _ f c g := Subtype.ext (mul_smul_comm c (v f) (v g))

@[simp] theorem smul_val {X Y : TwLin act} (c : k) (f : X ⟶ Y) : v (c • f) = c • (v f) := rfl

instance : MonoidalPreadditive (TwLin act) where
  whiskerLeft_zero := hom_ext (map_zero _)
  zero_whiskerRight := hom_ext rfl
  whiskerLeft_add _ _ := hom_ext (map_add _ _ _)
  add_whiskerRight _ _ := hom_ext rfl

instance : MonoidalLinear k (TwLin act) where
  whiskerLeft_smul X _ _ c f := hom_ext (map_smul (act X.as) c (v f))
  smul_whiskerRight _ _ _ _ _ := hom_ext rfl

/-- The box `a ∈ A` in the empty region, as a `k`-algebra map `A → End(𝟙)`. -/
def box : A →ₐ[k] End (𝟙_ (TwLin act)) where
  toFun a := (⟨a, fun h ↦ (h rfl).elim⟩ : 𝟙_ (TwLin act) ⟶ 𝟙_ (TwLin act))
  map_one' := rfl
  map_mul' a b := hom_ext (mul_comm a b)
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' c := hom_ext (by
    show algebraMap k A c = v (c • 𝟙 (𝟙_ (TwLin act)))
    rw [smul_val, id_val, Algebra.algebraMap_eq_smul_one])

@[simp] theorem box_val (a : A) : v (box (act := act) a) = a := rfl

end TwLin

end TwLin

/-- The braid move `sts ↦ tst` of `A₂` (`m_st = 3`). -/
def braidMoveA2 : (CoxeterMatrix.A 2).BraidMove where
  pre := []
  s := 1
  t := 0
  post := []
  ne := Fin.zero_lt_one.ne'
  finite := by simp [CoxeterMatrix.A]

/-- The vertex `sts` of the rex graph `Γ_{sts}` of `A₂`. -/
def rexSTS : cs₂.RexGraph (cs₂.wordProd [0, 1, 0]) where
  word := [0, 1, 0]
  reduced := isReduced_sts
  prod := rfl

section Coxeter

variable {B : Type u} {M : CoxeterMatrix B} {k A W : Type u} [CommRing k] [CommRing A]
  [Algebra k A] [Group W] (cs : CoxeterSystem M W) (act : W →* (A →ₐ[k] A))

/-- The generator `B_s`: the simple reflection `s`. -/
def gen (s : B) : TwLin act := ⟨cs.simple s⟩

@[simp] theorem gen_as (s : B) : (gen cs act s).as = cs.simple s := rfl

/-- `B_x` is the element `x̲`. -/
theorem foldr_as (x : List B) :
    ((x.map (gen cs act)).foldr (· ⊗ ·) (𝟙_ (TwLin act))).as = cs.wordProd x := by
  induction x with
  | nil => simp [CoxeterSystem.wordProd_nil]
  | cons s x ih => simp [CoxeterSystem.wordProd_cons, ih]

/-- Concatenation of words has value `1` both ways. -/
theorem wordAppendOf_v (x y : List B) :
    TwLin.v (StandardGraphs.wordAppendOf (gen cs act) x y).hom = 1 ∧
      TwLin.v (StandardGraphs.wordAppendOf (gen cs act) x y).inv = 1 := by
  induction x with
  | nil => exact ⟨rfl, rfl⟩
  | cons s x ih =>
    simp only [StandardGraphs.wordAppendOf]
    refine ⟨?_, ?_⟩
    · change act _ (TwLin.v (StandardGraphs.wordAppendOf (gen cs act) x y).hom) * 1 = 1
      rw [ih.1, map_one, mul_one]
    · change 1 * act _ (TwLin.v (StandardGraphs.wordAppendOf (gen cs act) x y).inv) = 1
      rw [ih.2, map_one, mul_one]

/-- A map in context is twisted by the word on its left. -/
theorem ctxOf_v (x w y z : List B) (g : StandardGraphs.wordOf (gen cs act) y ⟶
    StandardGraphs.wordOf (gen cs act) z) :
    TwLin.v (StandardGraphs.ctxOf (gen cs act) x w g) = act (cs.wordProd x) (TwLin.v g) := by
  have e := wordAppendOf_v cs act
  change TwLin.v (StandardGraphs.wordAppendOf (gen cs act) (x ++ y) w).hom *
      (TwLin.v (StandardGraphs.wordAppendOf (gen cs act) x y).hom *
        (act ((x.map (gen cs act)).foldr (· ⊗ ·) (𝟙_ (TwLin act))).as (TwLin.v g) *
          TwLin.v (StandardGraphs.wordAppendOf (gen cs act) x z).inv) *
      TwLin.v (StandardGraphs.wordAppendOf (gen cs act) (x ++ z) w).inv) = _
  rw [(e _ _).1, (e _ _).1, (e _ _).2, (e _ _).2, foldr_as]
  ring

/-- A composite of maps of value `1` has value `1`. -/
theorem v_comp_eq_one {X Y Z : TwLin act} (f : X ⟶ Y) (g : Y ⟶ Z) (hf : TwLin.v f = 1)
    (hg : TwLin.v g = 1) : TwLin.v (f ≫ g) = 1 := by
  rw [TwLin.comp_val, hf, hg, one_mul]

/-- A reindexing of equal words has value `1`. -/
theorem eqToHom_wordOf_v {x y : List B} (h : x = y) :
    TwLin.v (eqToHom (congrArg (StandardGraphs.wordOf (gen cs act)) h)) = 1 := by
  subst h
  rfl

/-- The rotation by one strand of a map of value `1`, with caps of value `1`, has value `1`. -/
theorem rotateOf_v (cap : ∀ s : B, gen cs act s ⊗ gen cs act s ≅ 𝟙_ (TwLin act))
    (hcap : ∀ s, TwLin.v (cap s).hom = 1 ∧ TwLin.v (cap s).inv = 1) (a d : B)
    (b c : List B)
    (g : StandardGraphs.wordOf (gen cs act) (a :: b) ⟶
      StandardGraphs.wordOf (gen cs act) (c ++ [d]))
    (hg : TwLin.v g = 1) :
    TwLin.v (StandardGraphs.rotateOf (gen cs act) cap a d b c g) = 1 := by
  have hcup : TwLin.v (StandardGraphs.cupOf (gen cs act) cap a) = 1 :=
    v_comp_eq_one _ _ _ (hcap a).2 ((TwLin.whiskerLeft_val _ _).trans
      (map_one _))
  have hcapd : TwLin.v (StandardGraphs.capOf (gen cs act) cap d) = 1 :=
    v_comp_eq_one _ _ _ ((TwLin.whiskerLeft_val _ _).trans
      (map_one _)) (hcap d).1
  unfold StandardGraphs.rotateOf
  refine v_comp_eq_one _ _ _ ((ctxOf_v cs act _ _ _ _ _).trans (by rw [hcup, map_one]))
    (v_comp_eq_one _ _ _ ?_ (v_comp_eq_one _ _ _
      ((ctxOf_v cs act _ _ _ _ _).trans (by rw [hg, map_one]))
      (v_comp_eq_one _ _ _ ?_ (v_comp_eq_one _ _ _
        ((ctxOf_v cs act _ _ _ _ _).trans (by rw [hcapd, map_one])) ?_)))) <;>
    exact eqToHom_wordOf_v cs act (by simp)

/-- A rex move built from vertices of value `1` has value `1`. -/
theorem rexMoveOf_v (vertex : ∀ s t : B, s ≠ t → M s t ≠ 0 →
      (StandardGraphs.wordOf (gen cs act) (braidWord M s t) ≅
        StandardGraphs.wordOf (gen cs act) (braidWord M t s)))
    (hv : ∀ s t hst hm, TwLin.v (vertex s t hst hm).hom = 1) {W' : Type*} [Group W']
    {cs' : CoxeterSystem M W'} {w : W'} {x y : cs'.RexGraph w} (p : Quiver.Path x y) :
    TwLin.v (StandardGraphs.rexMoveOf (gen cs act) vertex p) = 1 := by
  induction p with
  | nil => rfl
  | cons p e ih =>
    simp only [StandardGraphs.rexMoveOf]
    refine v_comp_eq_one _ _ _ ih (v_comp_eq_one _ _ _
      (eqToHom_wordOf_v cs act (Subtype.property e).1.symm)
      (v_comp_eq_one _ _ _ ?_ (eqToHom_wordOf_v cs act (Subtype.property e).2)))
    exact (ctxOf_v cs act _ _ _ _ _).trans (by rw [hv, map_one])

/-- `D_0^std` (for `A = k`), or the underlying `D_0^std`-structure of `StdBim` (for `A = R`):
caps `s s = 1`, the `2m_st`-valent vertices `sts⋯ = tst⋯`, all with value `1`. -/
abbrev zero (hinj : Function.Injective (algebraMap k A)) :
    M.StandardDiagrammaticCategoryZero k where
  C := TwLin act
  obj := gen cs act
  cap s := TwLin.isoOfEq (by simp [cs.simple_mul_simple_self])
  vertex s t _ _ := TwLin.isoOfEq (by rw [foldr_as, foldr_as, cs.wordProd_braidWord_eq])
  zigzag s := TwLin.hom_ext (by
    change (1 : A) * (1 * (1 * (act (cs.simple s) 1 * 1))) = 1
    simp)
  vertex_symm _ _ _ _ _ := rfl
  obj_iso X := by
    obtain ⟨x, hx⟩ := cs.wordProd_surjective X.as
    exact ⟨x, ⟨TwLin.isoOfEq (by rw [foldr_as, hx])⟩⟩
  smul_id_injective c c' hc := hinj (by
    have := congrArg TwLin.v hc
    simpa [Algebra.algebraMap_eq_smul_one] using this)
  zamolodchikov := by
    intro _ _ _ _ _ _ _ _ p q
    exact TwLin.hom_ext ((rexMoveOf_v cs act _ (fun _ _ _ _ ↦ rfl) p).trans
      (rexMoveOf_v cs act _ (fun _ _ _ _ ↦ rfl) q).symm)
  vertex_cyclic _ _ _ _ _ _ _ _ _ hb hc hb' hc' := by
    refine TwLin.hom_ext ((rotateOf_v cs act _ (fun _ ↦ ⟨rfl, rfl⟩) _ _ _ _ _ ?_).trans ?_)
    · exact v_comp_eq_one _ _ _ (eqToHom_wordOf_v cs act hb.symm)
        (v_comp_eq_one _ _ _ rfl (eqToHom_wordOf_v cs act hc))
    · exact (v_comp_eq_one _ _ _ (eqToHom_wordOf_v cs act hb')
        (v_comp_eq_one _ _ _ rfl (eqToHom_wordOf_v cs act hc'))).symm

theorem zero_wordAppend_v (hinj : Function.Injective (algebraMap k A)) (x y : List B) :
    TwLin.v ((zero cs act hinj).wordAppend x y).hom = 1 ∧
      TwLin.v ((zero cs act hinj).wordAppend x y).inv = 1 := by
  induction x with
  | nil => exact ⟨rfl, rfl⟩
  | cons s x ih =>
    simp only [CoxeterMatrix.StandardDiagrammaticCategoryZero.wordAppend]
    refine ⟨?_, ?_⟩
    · change act _ (TwLin.v ((zero cs act hinj).wordAppend x y).hom) * 1 = 1
      rw [ih.1, map_one, mul_one]
    · change 1 * act _ (TwLin.v ((zero cs act hinj).wordAppend x y).inv) = 1
      rw [ih.2, map_one, mul_one]

theorem zero_ctx_v (hinj : Function.Injective (algebraMap k A)) (x w y z : List B)
    (g : (zero cs act hinj).word y ⟶ (zero cs act hinj).word z) :
    TwLin.v ((zero cs act hinj).ctx x w g) = act (cs.wordProd x) (TwLin.v g) := by
  have e := zero_wordAppend_v cs act hinj
  change TwLin.v ((zero cs act hinj).wordAppend (x ++ y) w).hom *
      (TwLin.v ((zero cs act hinj).wordAppend x y).hom *
        (act ((x.map (gen cs act)).foldr (· ⊗ ·) (𝟙_ (TwLin act))).as (TwLin.v g) *
          TwLin.v ((zero cs act hinj).wordAppend x z).inv) *
      TwLin.v ((zero cs act hinj).wordAppend (x ++ z) w).inv) = _
  rw [(e _ _).1, (e _ _).1, (e _ _).2, (e _ _).2, foldr_as]
  ring

end Coxeter

section Std

open CoxeterMatrix

variable {B : Type u} {M : CoxeterMatrix B} {W : Type u} [Group W] (cs : CoxeterSystem M W)
  {k h : Type u} [CommRing k] [AddCommGroup h] [Module k h] [Module.Free k h] [Module.Finite k h]
  (P : M.Realization k h)

local notation "𝓡" => SymmetricAlgebra k (Dual k h)

theorem polyAction_mul (w w' : W) :
    P.polyAction cs (w * w') = (P.polyAction cs w).comp (P.polyAction cs w') := by
  apply SymmetricAlgebra.algHom_ext
  refine LinearMap.ext fun φ ↦ ?_
  show P.polyAction cs (w * w') (SymmetricAlgebra.ι k _ φ) =
    P.polyAction cs w (P.polyAction cs w' (SymmetricAlgebra.ι k _ φ))
  simp only [Realization.polyAction, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply]
  congr 1
  refine LinearMap.ext fun v ↦ ?_
  simp only [mul_inv_rev, map_mul, LinearMap.dualMap_apply, End.mul_apply]

theorem polyAction_one : P.polyAction cs 1 = AlgHom.id k 𝓡 := by
  apply SymmetricAlgebra.algHom_ext
  refine LinearMap.ext fun φ ↦ ?_
  simp [Realization.polyAction, Module.End.one_eq_id, LinearMap.dualMap_id]

/-- The action of `W` on `R = Sym(𝔥^*)` as a monoid map. -/
def polyHom : W →* (𝓡 →ₐ[k] 𝓡) where
  toFun := P.polyAction cs
  map_one' := polyAction_one cs P
  map_mul' w w' := polyAction_mul cs P w w'

@[simp] theorem polyHom_apply (w : W) (f : 𝓡) : polyHom cs P w f = P.polyAction cs w f := rfl

omit [Module.Free k h] [Module.Finite k h] in
theorem algebraMap_injective : Function.Injective (algebraMap k 𝓡) := fun a b hab ↦ by
  simpa using congrArg (SymmetricAlgebra.lift (0 : Dual k h →ₗ[k] k)) hab

/-- `D^std`, realized as `StdBim`: boxes `f ∈ R` act on `R_x` by left multiplication. -/
abbrev std : P.StandardDiagrammaticCategory cs where
  toStandardDiagrammaticCategoryZero :=
    zero cs (polyHom cs P) (algebraMap_injective (k := k) (h := h))
  box := TwLin.box
  box_injective _ _ hab := congrArg TwLin.v hab
  slide s f := TwLin.hom_ext (by
    change (1 : 𝓡) * (f * 1) =
      1 * (polyHom cs P (cs.simple s) (P.polyAction cs (cs.simple s) f) * 1)
    rw [polyHom_apply, ← AlgHom.comp_apply, ← polyAction_mul, cs.simple_mul_simple_self,
      polyAction_one, AlgHom.id_apply])

/-- Left multiplication by `a` as a bimodule map `R_x → R_y` (`a = 0` unless `x = y`). -/
def mulMap {x y : W} (a : 𝓡) (ha : x ≠ y → a = 0) :
    P.StandardBimodule cs x →ₗ[𝓡 ⊗[k] 𝓡] P.StandardBimodule cs y where
  toFun m := (a * (show 𝓡 from m) : 𝓡)
  map_add' m m' := mul_add a (show 𝓡 from m) (show 𝓡 from m')
  map_smul' t m := by
    change a * (Algebra.TensorProduct.productMap (AlgHom.id k 𝓡) (P.polyAction cs x) t *
        (show 𝓡 from m)) =
      Algebra.TensorProduct.productMap (AlgHom.id k 𝓡) (P.polyAction cs y) t *
        (a * (show 𝓡 from m))
    by_cases hxy : x = y
    · subst hxy; ring
    · rw [ha hxy, zero_mul, zero_mul, mul_zero]

/-- `F^std : StdBim → R`-bimodules, `x ↦ R_x`, `f ↦ f · -`. -/
def stdFunctor : TwLin (polyHom cs P) ⥤ ModuleCat.{u} (𝓡 ⊗[k] 𝓡) where
  obj X := ModuleCat.of _ (P.StandardBimodule cs X.as)
  map f := ModuleCat.ofHom (mulMap cs P (TwLin.v f) (TwLin.v_supp f))
  map_id X := by
    ext m
    exact one_mul (show 𝓡 from m)
  map_comp f g := by
    ext m
    change TwLin.v f * TwLin.v g * (show 𝓡 from m) = TwLin.v g * (TwLin.v f * (show 𝓡 from m))
    ring

instance : (stdFunctor cs P).Additive where
  map_add {X Y f g} := by
    ext m
    change (TwLin.v f + TwLin.v g) * (show 𝓡 from m) =
      TwLin.v f * (show 𝓡 from m) + TwLin.v g * (show 𝓡 from m)
    ring

/-- `R_x = R_y` for `x = y`, the identity on `R`. -/
def stdIso {x y : W} (hxy : x = y) :
    ModuleCat.of (𝓡 ⊗[k] 𝓡) (P.StandardBimodule cs x) ≅
      ModuleCat.of (𝓡 ⊗[k] 𝓡) (P.StandardBimodule cs y) where
  hom := ModuleCat.ofHom (mulMap cs P 1 (fun h ↦ (h hxy).elim))
  inv := ModuleCat.ofHom (mulMap cs P 1 (fun h ↦ (h hxy.symm).elim))
  hom_inv_id := by
    ext m
    exact (one_mul _).trans (one_mul (show 𝓡 from m))
  inv_hom_id := by
    ext m
    exact (one_mul _).trans (one_mul (show 𝓡 from m))

theorem std_coeff {y z : List B} (g : (std cs P).word y ⟶ (std cs P).word z) :
    (std cs P).coeff (stdFunctor cs P) (fun x ↦ stdIso cs P (foldr_as cs _ x)) g = TwLin.v g := by
  change (1 : 𝓡) * (TwLin.v g * (1 * 1)) = _
  ring

/-- `F^std : D^std → StdBim` on the `StdBim` model of `D^std`. -/
def stdF : P.StandardFunctor (std cs P) where
  functor := stdFunctor cs P
  objIso x := stdIso cs P (foldr_as cs _ x)
  coeff_box f := (std_coeff cs P _).trans rfl
  coeff_cap s := by
    refine (std_coeff cs P _).trans ?_
    change P.polyAction cs (cs.simple s) 1 * 1 = 1
    rw [map_one, mul_one]
  coeff_vertex _ _ _ _ := (std_coeff cs P _).trans rfl
  coeff_ctx x w y z g :=
    (std_coeff cs P _).trans ((zero_ctx_v cs (polyHom cs P)
      (algebraMap_injective (k := k) (h := h)) x w y z g).trans
        (congrArg (P.polyAction cs (cs.wordProd x)) (std_coeff cs P g).symm))

end Std

section A1

/-- The Coxeter system of `A₁`. -/
abbrev cs₁ : CoxeterSystem (CoxeterMatrix.A 1) (CoxeterMatrix.A 1).Group :=
  (CoxeterMatrix.A 1).toCoxeterSystem

/-- The realization `𝔥 = ℚ`, `α_s^∨ = 1`, `α_s = 2 · id` of `A₁`. -/
def realA1 : (CoxeterMatrix.A 1).Realization ℚ ℚ where
  coroot _ := 1
  root _ := 2 • LinearMap.id
  root_coroot _ := by norm_num
  isLiftable i i' := by
    rw [Subsingleton.elim i' i, (CoxeterMatrix.A 1).diagonal i, pow_one]
    exact preReflection_mul_self (by norm_num)
  twoColorQuantum_eq_zero s t hst := (hst (Subsingleton.elim s t)).elim

theorem polyAction_simple_root (s : Fin 1) :
    realA1.polyAction cs₁ (cs₁.simple s) (SymmetricAlgebra.ι ℚ _ (realA1.root s)) =
      -SymmetricAlgebra.ι ℚ _ (realA1.root s) := by
  simp only [CoxeterMatrix.Realization.polyAction, SymmetricAlgebra.lift_ι_apply,
    LinearMap.comp_apply, CoxeterSystem.inv_simple, CoxeterMatrix.Realization.representation_simple]
  rw [← map_neg]
  congr 1
  ext
  rw [LinearMap.dualMap_apply, Module.preReflection_apply, map_sub, map_smul, realA1.root_coroot,
    smul_eq_mul, LinearMap.neg_apply]
  ring

end A1

section A1Span

open StandardGraphs

/-- `D_0^std` for `A₁` over `ℚ` (the twisted linearization of `W = ℤ/2`). -/
abbrev stdZeroA1 : (CoxeterMatrix.A 1).StandardDiagrammaticCategoryZero ℚ :=
  zero cs₁ (1 : (CoxeterMatrix.A 1).Group →* (ℚ →ₐ[ℚ] ℚ)) (algebraMap ℚ ℚ).injective

/-- The cap of `stdZeroA1` has value `1`. -/
theorem capOf_v_A1 : TwLin.v (capOf stdZeroA1.obj stdZeroA1.cap 0) = 1 :=
  v_comp_eq_one _ _ _ ((TwLin.whiskerLeft_val _ _).trans (map_one _)) rfl

/-- The cup of `stdZeroA1` has value `1`. -/
theorem cupOf_v_A1 : TwLin.v (cupOf stdZeroA1.obj stdZeroA1.cap 0) = 1 :=
  v_comp_eq_one _ _ _ rfl ((TwLin.whiskerLeft_val _ _).trans (map_one _))

/-- `B_{s^n} → B_{s^(n mod 2)}` and back, standard graphs of value `1`. -/
theorem conn_A1 (n : ℕ) :
    (∃ f : wordOf stdZeroA1.obj (List.replicate n 0) ⟶
        wordOf stdZeroA1.obj (List.replicate (n % 2) 0),
      IsStandardGraph stdZeroA1.obj stdZeroA1.cap stdZeroA1.vertex f ∧ TwLin.v f = 1) ∧
    (∃ g : wordOf stdZeroA1.obj (List.replicate (n % 2) 0) ⟶
        wordOf stdZeroA1.obj (List.replicate n 0),
      IsStandardGraph stdZeroA1.obj stdZeroA1.cap stdZeroA1.vertex g ∧ TwLin.v g = 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => exact ⟨⟨𝟙 _, .reindex rfl, rfl⟩, ⟨𝟙 _, .reindex rfl, rfl⟩⟩
    | 1, _ => exact ⟨⟨𝟙 _, .reindex rfl, rfl⟩, ⟨𝟙 _, .reindex rfl, rfl⟩⟩
    | n + 2, ih =>
      obtain ⟨⟨f, hf, hfv⟩, ⟨g, hg, hgv⟩⟩ := ih n (by omega)
      have e1 : List.replicate (n + 2) (0 : Fin 1) = [] ++ [0, 0] ++ List.replicate n 0 := by
        simp [List.replicate_succ]
      have e2 : ([] : List (Fin 1)) ++ [] ++ List.replicate n 0 = List.replicate n 0 := by simp
      have e3 : List.replicate (n % 2) (0 : Fin 1) = List.replicate ((n + 2) % 2) 0 := by
        rw [Nat.add_mod_right]
      refine ⟨⟨eqToHom (congrArg (wordOf stdZeroA1.obj) e1) ≫
          ctxOf stdZeroA1.obj [] (List.replicate n 0) (capOf stdZeroA1.obj stdZeroA1.cap 0) ≫
          eqToHom (congrArg (wordOf stdZeroA1.obj) e2) ≫ f ≫
          eqToHom (congrArg (wordOf stdZeroA1.obj) e3), ?_, ?_⟩,
        ⟨eqToHom (congrArg (wordOf stdZeroA1.obj) e3.symm) ≫ g ≫
          eqToHom (congrArg (wordOf stdZeroA1.obj) e2.symm) ≫
          ctxOf stdZeroA1.obj [] (List.replicate n 0) (cupOf stdZeroA1.obj stdZeroA1.cap 0) ≫
          eqToHom (congrArg (wordOf stdZeroA1.obj) e1.symm), ?_, ?_⟩⟩
      · exact .comp (.reindex e1) (.comp (.capCtx _ _ _) (.comp (.reindex e2) (.comp hf
          (.reindex e3))))
      · exact v_comp_eq_one _ _ _ (eqToHom_wordOf_v cs₁ _ e1) (v_comp_eq_one _ _ _
          ((ctxOf_v cs₁ _ _ _ _ _ _).trans (by rw [capOf_v_A1, map_one]))
          (v_comp_eq_one _ _ _ (eqToHom_wordOf_v cs₁ _ e2)
            (v_comp_eq_one _ _ _ hfv (eqToHom_wordOf_v cs₁ _ e3))))
      · exact .comp (.reindex e3.symm) (.comp hg (.comp (.reindex e2.symm) (.comp (.cupCtx _ _ _)
          (.reindex e1.symm))))
      · exact v_comp_eq_one _ _ _ (eqToHom_wordOf_v cs₁ _ e3.symm) (v_comp_eq_one _ _ _ hgv
          (v_comp_eq_one _ _ _ (eqToHom_wordOf_v cs₁ _ e2.symm) (v_comp_eq_one _ _ _
            ((ctxOf_v cs₁ _ _ _ _ _ _).trans (by rw [cupOf_v_A1, map_one]))
            (eqToHom_wordOf_v cs₁ _ e1.symm))))

/-- The parity of the length of a word of `A₁` is that of its product. -/
theorem lengthParity_wordProd_A1 (x : List (Fin 1)) :
    cs₁.lengthParity (cs₁.wordProd x) = Multiplicative.ofAdd (x.length : ZMod 2) := by
  induction x with
  | nil => simp [CoxeterSystem.wordProd_nil]
  | cons s x ih =>
    rw [CoxeterSystem.wordProd_cons, map_mul, ih, CoxeterSystem.lengthParity_simple,
      ← ofAdd_add, List.length_cons, Nat.cast_succ, add_comm]

/-- In `D_0^std` for `A₁` every map `B_x → B_y` is a multiple of a standard graph. -/
theorem span_A1 (x y : List (Fin 1)) :
    Submodule.span ℚ {f : wordOf stdZeroA1.obj x ⟶ wordOf stdZeroA1.obj y |
      IsStandardGraph stdZeroA1.obj stdZeroA1.cap stdZeroA1.vertex f} = ⊤ := by
  refine eq_top_iff.2 fun g _ ↦ ?_
  have hx' : (wordOf stdZeroA1.obj x).as = cs₁.wordProd x := foldr_as cs₁ _ x
  have hy' : (wordOf stdZeroA1.obj y).as = cs₁.wordProd y := foldr_as cs₁ _ y
  by_cases hxy : cs₁.wordProd x = cs₁.wordProd y
  · have hx : x = List.replicate x.length 0 :=
      List.eq_replicate_iff.2 ⟨rfl, fun b _ ↦ Subsingleton.elim b 0⟩
    have hy : y = List.replicate y.length 0 :=
      List.eq_replicate_iff.2 ⟨rfl, fun b _ ↦ Subsingleton.elim b 0⟩
    have hp : x.length % 2 = y.length % 2 := by
      have h := congrArg cs₁.lengthParity hxy
      rw [lengthParity_wordProd_A1, lengthParity_wordProd_A1] at h
      exact (ZMod.natCast_eq_natCast_iff' _ _ _).1 (Multiplicative.ofAdd.injective h)
    have hp' : List.replicate (x.length % 2) (0 : Fin 1) = List.replicate (y.length % 2) 0 := by
      rw [hp]
    obtain ⟨⟨f, hf, hfv⟩, -⟩ := conn_A1 x.length
    obtain ⟨-, ⟨g', hg', hg'v⟩⟩ := conn_A1 y.length
    have hF : IsStandardGraph stdZeroA1.obj stdZeroA1.cap stdZeroA1.vertex
        (eqToHom (congrArg (wordOf stdZeroA1.obj) hx) ≫ f ≫
          eqToHom (congrArg (wordOf stdZeroA1.obj) hp') ≫ g' ≫
          eqToHom (congrArg (wordOf stdZeroA1.obj) hy.symm)) :=
      .comp (.reindex hx) (.comp hf (.comp (.reindex hp') (.comp hg' (.reindex hy.symm))))
    have hFv : TwLin.v (eqToHom (congrArg (wordOf stdZeroA1.obj) hx) ≫ f ≫
          eqToHom (congrArg (wordOf stdZeroA1.obj) hp') ≫ g' ≫
          eqToHom (congrArg (wordOf stdZeroA1.obj) hy.symm)) = 1 :=
      v_comp_eq_one _ _ _ (eqToHom_wordOf_v cs₁ _ hx) (v_comp_eq_one _ _ _ hfv
        (v_comp_eq_one _ _ _ (eqToHom_wordOf_v cs₁ _ hp') (v_comp_eq_one _ _ _ hg'v
          (eqToHom_wordOf_v cs₁ _ hy.symm))))
    have hg : g = TwLin.v g • (eqToHom (congrArg (wordOf stdZeroA1.obj) hx) ≫ f ≫
          eqToHom (congrArg (wordOf stdZeroA1.obj) hp') ≫ g' ≫
          eqToHom (congrArg (wordOf stdZeroA1.obj) hy.symm)) :=
      TwLin.hom_ext (by rw [TwLin.smul_val, hFv, smul_eq_mul, mul_one])
    rw [hg]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hF)
  · have hg : g = 0 := TwLin.hom_ext (by
      rw [TwLin.zero_val]
      exact TwLin.v_supp g (by rw [hx', hy']; exact hxy))
    rw [hg]
    exact Submodule.zero_mem _

/-- `D_0^std` for `A₁` over `ℚ`, generated by standard graphs. -/
def stdGraphZeroA1 : (CoxeterMatrix.A 1).StandardGraphCategoryZero ℚ where
  toStandardDiagrammaticCategoryZero := stdZeroA1
  span_standardGraph := span_A1

end A1Span

section Localized

attribute [local instance] CategoryTheory.endofunctorMonoidalCategory

local notation "R₁" => SymmetricAlgebra ℚ (Dual ℚ ℚ)
local notation "Q₁" => FractionRing (SymmetricAlgebra ℚ (Dual ℚ ℚ))

/-- The simple reflection acting on `R`. -/
def ps : R₁ →ₐ[ℚ] R₁ := realA1.polyAction cs₁ (cs₁.simple 0)

theorem ps_ps (f : R₁) : ps (ps f) = f := by
  rw [ps, ← AlgHom.comp_apply, ← polyAction_mul, cs₁.simple_mul_simple_self,
    polyAction_one, AlgHom.id_apply]

theorem ps_injective : Function.Injective ps := fun a b hab ↦ by
  rw [← ps_ps a, hab, ps_ps]

/-- The simple reflection acting on `Q = Frac(R)`. -/
def σ : Q₁ →+* Q₁ := IsLocalization.map Q₁ ps.toRingHom
  (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ ps_injective)

theorem σ_alg (f : R₁) : σ (algebraMap R₁ Q₁ f) = algebraMap R₁ Q₁ (ps f) :=
  IsLocalization.map_eq _ _

theorem σ_σ (q : Q₁) : σ (σ q) = q := by
  have : σ.comp σ = RingHom.id Q₁ := IsLocalization.ringHom_ext (nonZeroDivisors R₁)
    (RingHom.ext fun f ↦ by simp [σ_alg, ps_ps])
  exact congrArg (fun φ : Q₁ →+* Q₁ ↦ φ q) this

theorem σ_rat (c : ℚ) : σ (algebraMap ℚ Q₁ c) = algebraMap ℚ Q₁ c := by
  rw [IsScalarTower.algebraMap_apply ℚ R₁ Q₁, σ_alg, AlgHom.commutes]

/-- The root `α_s ∈ Q`. -/
def αQ : Q₁ := algebraMap R₁ Q₁ (SymmetricAlgebra.ι ℚ _ (realA1.root 0))

theorem σ_αQ : σ αQ = -αQ := by
  rw [αQ, σ_alg, ps, polyAction_simple_root 0, map_neg]

theorem αQ_ne_zero : αQ ≠ 0 := by
  intro h
  have h1 : SymmetricAlgebra.ι ℚ _ (realA1.root 0) = 0 :=
    IsFractionRing.injective R₁ Q₁ (h.trans (map_zero _).symm)
  have h2 := congrArg (SymmetricAlgebra.lift (Module.Dual.eval ℚ ℚ 1)) h1
  simp [realA1] at h2

/-- `M ↦ M^s`: `M` with `Q` acting through `s`. -/
abbrev Tw : ModuleCat.{0} Q₁ ⥤ ModuleCat.{0} Q₁ := ModuleCat.restrictScalars σ

/-- `B_s = - ⊗_Q (Q ⊕ Q_s)`: `M ↦ M ⊕ M^s`. -/
def Bf : ModuleCat.{0} Q₁ ⥤ ModuleCat.{0} Q₁ where
  obj M := ModuleCat.of Q₁ (M × Tw.obj M)
  map f := ModuleCat.ofHom (f.hom.prodMap (Tw.map f).hom)
  map_id _ := rfl
  map_comp _ _ := rfl

variable {M N : ModuleCat.{0} Q₁}

/-- `M^s → M`, the identity of the underlying group. -/
def un (m : Tw.obj M) : M := m

/-- `M → M^s`, the identity of the underlying group. -/
def tw (m : M) : Tw.obj M := m

@[simp] theorem un_tw (m : M) : un (tw m) = m := rfl
@[simp] theorem tw_un (m : Tw.obj M) : tw (un m) = m := rfl
@[simp] theorem un_add (m m' : Tw.obj M) : un (m + m') = un m + un m' := rfl
@[simp] theorem un_sub (m m' : Tw.obj M) : un (m - m') = un m - un m' := rfl
@[simp] theorem un_neg (m : Tw.obj M) : un (-m) = -un m := rfl
@[simp] theorem un_zero : un (0 : Tw.obj M) = 0 := rfl
@[simp] theorem un_smul (q : Q₁) (m : Tw.obj M) : un (q • m) = σ q • un m := rfl
theorem ext_tw (m m' : Tw.obj M) (h : un m = un m') : m = m' := h

@[simp] theorem Bf_map_apply (f : M ⟶ N) (x : Bf.obj M) :
    (Bf.map f).hom x = (f.hom x.1, tw (f.hom (un x.2))) := rfl

instance : Bf.Additive where
  map_add := rfl

instance : Bf.Linear ℚ where
  map_smul f c := by
    ext x
    refine Prod.ext rfl (ext_tw _ _ ?_)
    change (c • f).hom (un x.2) = σ (algebraMap ℚ Q₁ c) • f.hom (un x.2)
    rw [σ_rat]
    rfl

variable (M)

/-- The start dot `m ↦ (α_s m, 0)`. -/
def dotS : M →ₗ[Q₁] Bf.obj M where
  toFun m := (αQ • m, 0)
  map_add' m m' := Prod.ext (smul_add _ _ _) (add_zero _).symm
  map_smul' q m := Prod.ext (smul_comm αQ q m) (smul_zero _).symm

/-- The end dot `(a, b) ↦ a`. -/
def dotE : Bf.obj M →ₗ[Q₁] M := LinearMap.fst Q₁ M (Tw.obj M)

/-- The merge `((a, b), (c, d)) ↦ (α_s⁻¹ (a - d), α_s⁻¹ (c - b))`. -/
def mergeL : Bf.obj (Bf.obj M) →ₗ[Q₁] Bf.obj M where
  toFun x := (αQ⁻¹ • (x.1.1 - un (un x.2).2), tw (αQ⁻¹ • ((un x.2).1 - un x.1.2)))
  map_add' x y := by
    refine Prod.ext ?_ (ext_tw _ _ ?_)
    · change αQ⁻¹ • ((x.1.1 + y.1.1) - (un (un x.2).2 + un (un y.2).2)) =
        αQ⁻¹ • (x.1.1 - un (un x.2).2) + αQ⁻¹ • (y.1.1 - un (un y.2).2)
      rw [← smul_add]; congr 1; abel
    · change αQ⁻¹ • (((un x.2).1 + (un y.2).1) - (un x.1.2 + un y.1.2)) =
        αQ⁻¹ • ((un x.2).1 - un x.1.2) + αQ⁻¹ • ((un y.2).1 - un y.1.2)
      rw [← smul_add]; congr 1; abel
  map_smul' q x := by
    refine Prod.ext ?_ (ext_tw _ _ ?_)
    · change αQ⁻¹ • (q • x.1.1 - σ (σ q) • un (un x.2).2) =
        q • (αQ⁻¹ • (x.1.1 - un (un x.2).2))
      rw [σ_σ, ← smul_sub, smul_comm]
    · change αQ⁻¹ • (σ q • (un x.2).1 - σ q • un x.1.2) =
        σ q • (αQ⁻¹ • ((un x.2).1 - un x.1.2))
      rw [← smul_sub, smul_comm]

/-- The split `(u, v) ↦ ((u, v), (v, u))`. -/
def splitL : Bf.obj M →ₗ[Q₁] Bf.obj (Bf.obj M) where
  toFun x := ((x.1, x.2), tw (un x.2, tw x.1))
  map_add' x y := rfl
  map_smul' q x := by
    refine Prod.ext rfl (ext_tw _ _ (Prod.ext rfl (ext_tw _ _ ?_)))
    change q • x.1 = σ (σ q) • x.1
    rw [σ_σ]

variable {M}

@[simp] theorem dotS_apply (m : M) : dotS M m = (αQ • m, 0) := rfl
@[simp] theorem dotE_apply (x : Bf.obj M) : dotE M x = x.1 := rfl
@[simp] theorem mergeL_apply (x : Bf.obj (Bf.obj M)) : mergeL M x =
    (αQ⁻¹ • (x.1.1 - un (un x.2).2), tw (αQ⁻¹ • ((un x.2).1 - un x.1.2))) := rfl
@[simp] theorem splitL_apply (x : Bf.obj M) :
    splitL M x = ((x.1, x.2), tw (un x.2, tw x.1)) := rfl

/-- Bott–Samelson functors `B_x = B_{x₁} ⋙ ⋯ ⋙ B_{xₙ}`. -/
def word : List (Fin 1) → (ModuleCat.{0} Q₁ ⥤ ModuleCat.{0} Q₁)
  | [] => 𝟭 _
  | _ :: x => Bf ⋙ word x

instance word_additive : ∀ x, (word x).Additive
  | [] => inferInstanceAs (𝟭 _).Additive
  | _ :: x => have := word_additive x; inferInstanceAs (Bf ⋙ word x).Additive

instance word_linear : ∀ x, (word x).Linear ℚ
  | [] => inferInstanceAs ((𝟭 _).Linear ℚ)
  | _ :: x => have := word_linear x; inferInstanceAs ((Bf ⋙ word x).Linear ℚ)

/-- Being a Bott–Samelson functor. -/
def Pw : ObjectProperty (ModuleCat.{0} Q₁ ⥤ ModuleCat.{0} Q₁) := fun F ↦ ∃ x, F = word x

theorem word_append (x y : List (Fin 1)) : word x ⋙ word y = word (x ++ y) := by
  induction x with
  | nil => rfl
  | cons s x ih => exact congrArg (Bf ⋙ ·) ih

instance : Pw.IsMonoidal where
  prop_unit := ⟨[], rfl⟩
  prop_tensor := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x ++ y, word_append x y⟩

/-- `D_Q` for `A₁`: the Bott–Samelson functors on `Q`-modules and all natural transformations. -/
abbrev CQ : Type 1 := Pw.FullSubcategory

instance (Z : CQ) : Z.obj.Additive := by
  obtain ⟨F, x, rfl⟩ := Z
  exact word_additive x

instance (Z : CQ) : Z.obj.Linear ℚ := by
  obtain ⟨F, x, rfl⟩ := Z
  exact word_linear x

instance : MonoidalPreadditive CQ where
  whiskerLeft_zero := by intros; ext; rfl
  zero_whiskerRight {X Y Z} := by
    ext M : 3
    exact X.obj.map_zero _ _
  whiskerLeft_add _ _ := by ext; rfl
  add_whiskerRight {X Y Z} f g := by
    ext M : 3
    exact X.obj.map_add

instance : MonoidalLinear ℚ CQ where
  whiskerLeft_smul _ _ _ _ _ := by ext; rfl
  smul_whiskerRight c {Y Z} f X := by
    ext M : 3
    exact X.obj.map_smul _ _

/-- The start dot `𝟙 → B_s`. -/
def startDotT : 𝟭 (ModuleCat.{0} Q₁) ⟶ Bf where
  app M := ModuleCat.ofHom (dotS M)
  naturality _ _ f := by
    ext x
    exact Prod.ext (map_smul f.hom αQ x).symm (map_zero f.hom).symm

/-- The end dot `B_s → 𝟙`. -/
def endDotT : Bf ⟶ 𝟭 (ModuleCat.{0} Q₁) where
  app M := ModuleCat.ofHom (dotE M)

/-- The merge `B_s B_s → B_s`. -/
def mergeT : Bf ⋙ Bf ⟶ Bf where
  app M := ModuleCat.ofHom (mergeL M)
  naturality _ _ f := by
    ext x
    refine Prod.ext ?_ (ext_tw _ _ ?_)
    · change αQ⁻¹ • (f.hom x.1.1 - f.hom (un (un x.2).2)) =
        f.hom (αQ⁻¹ • (x.1.1 - un (un x.2).2))
      rw [map_smul, map_sub]
    · change αQ⁻¹ • (f.hom (un x.2).1 - f.hom (un x.1.2)) =
        f.hom (αQ⁻¹ • ((un x.2).1 - un x.1.2))
      rw [map_smul, map_sub]

/-- The split `B_s → B_s B_s`. -/
def splitT : Bf ⟶ Bf ⋙ Bf where
  app M := ModuleCat.ofHom (splitL M)

/-- Multiplication by `q` on every `Q`-module. -/
def boxNat (q : Q₁) : 𝟭 (ModuleCat.{0} Q₁) ⟶ 𝟭 _ where
  app M := ModuleCat.ofHom (q • LinearMap.id)
  naturality _ _ f := by
    ext x
    exact (map_smul f.hom q x).symm

theorem end_ext {φ ψ : End (𝟙_ CQ)}
    (h : ∀ M x, ((φ : 𝟙_ CQ ⟶ 𝟙_ CQ).hom.app M).hom x =
      ((ψ : 𝟙_ CQ ⟶ 𝟙_ CQ).hom.app M).hom x) :
    φ = ψ :=
  ObjectProperty.hom_ext _
    (NatTrans.ext (funext fun M ↦ ModuleCat.hom_ext (LinearMap.ext (h M))))

/-- `Q`-boxes: `q ↦ (q · -)`. -/
def boxQ1 : Q₁ →ₐ[ℚ] End (𝟙_ CQ) where
  toFun q := ObjectProperty.homMk (boxNat q)
  map_one' := end_ext fun _ _ ↦ one_smul _ _
  map_mul' q q' := end_ext fun _ x ↦ mul_smul q q' x
  map_zero' := end_ext fun _ _ ↦ zero_smul _ _
  map_add' q q' := end_ext fun _ x ↦ add_smul q q' x
  commutes' _ := end_ext fun _ _ ↦ rfl

/-- `B_s` in `D_Q`. -/
def objB : CQ := ⟨Bf, [0], (Functor.comp_id Bf).symm⟩

/-- The Elias–Williamson generators of `D_Q` for `A₁`. -/
def gensQ : realA1.SoergelGenerators CQ where
  obj _ := objB
  box := boxQ1.comp (IsScalarTower.toAlgHom ℚ R₁ Q₁)
  startDot _ := ObjectProperty.homMk startDotT
  endDot _ := ObjectProperty.homMk endDotT
  merge _ := ObjectProperty.homMk mergeT
  split _ := ObjectProperty.homMk splitT
  vertex s t h := (h (Subsingleton.elim s t)).elim

theorem foldr_obj (x : List (Fin 1)) :
    ((x.map gensQ.obj).foldr (· ⊗ ·) (𝟙_ CQ)).obj = word x := by
  induction x with
  | nil => rfl
  | cons s x ih =>
    change Bf ⋙ _ = Bf ⋙ word x
    rw [ih]

theorem σ_αQ_inv : σ αQ⁻¹ = -αQ⁻¹ := by
  rw [map_inv₀, σ_αQ, inv_neg]

theorem assoc_aux (a d g f : M) :
    αQ⁻¹ • (αQ⁻¹ • (a - d) - αQ⁻¹ • (g - f)) =
      αQ⁻¹ • (αQ⁻¹ • (a - g) - σ αQ⁻¹ • (f - d)) := by
  rw [σ_αQ_inv, neg_smul, sub_neg_eq_add, ← smul_sub, ← smul_add]
  congr 2
  abel

theorem frob_aux (a b : M) : αQ⁻¹ • (a - b) = σ αQ⁻¹ • (b - a) := by
  rw [σ_αQ_inv, neg_smul, ← smul_neg, neg_sub]

theorem forcing_aux (f g : R₁)
    (hfg : SymmetricAlgebra.ι ℚ _ (realA1.root 0) * g =
      f - realA1.polyAction cs₁ (cs₁.simple 0) f)
    (m : M) : algebraMap R₁ Q₁ f • m =
      algebraMap R₁ Q₁ (realA1.polyAction cs₁ (cs₁.simple 0) f) • m +
        αQ • (algebraMap R₁ Q₁ g • m) := by
  rw [smul_smul, ← add_smul]
  congr 1
  rw [αQ, ← map_mul, hfg, ← map_add]
  congr 1
  ring

theorem forcing_aux' (f : R₁) (m : M) :
    algebraMap R₁ Q₁ f • m = σ (algebraMap R₁ Q₁ (ps f)) • m + 0 := by
  rw [add_zero, σ_alg, ps_ps]

/-- `D_Q` for `A₁` as a diagrammatic Hecke category (one-colour relations). -/
abbrev heckeQ : realA1.DiagrammaticHeckeModel cs₁ where
  C := CQ
  gens := gensQ
  root_surjective _ y := ⟨y / 2, by simp [realA1]; ring⟩
  multiColour J hJ := absurd hJ (by
    have := J.card_le_univ
    simp only [Fintype.card_fin] at this
    omega)
  obj_iso X := by
    obtain ⟨F, x, rfl⟩ := X
    exact ⟨x, ⟨Pw.isoMk (eqToIso (foldr_obj x).symm)⟩⟩
  box_injective f g hfg := by
    have := congrArg (fun φ : End (𝟙_ CQ) ↦
      ((φ : 𝟙_ CQ ⟶ 𝟙_ CQ).hom.app (ModuleCat.of Q₁ Q₁)).hom (1 : Q₁)) hfg
    exact IsFractionRing.injective R₁ Q₁ (by simpa [gensQ, boxQ1, boxNat] using this)
  unit _ := by
    ext M x
    refine Prod.ext ?_ (ext_tw _ _ ?_)
    · change αQ⁻¹ • (αQ • x.1 - 0) = x.1
      rw [sub_zero, smul_smul, inv_mul_cancel₀ αQ_ne_zero, one_smul]
    · change αQ⁻¹ • (αQ • un x.2 - 0) = un x.2
      rw [sub_zero, smul_smul, inv_mul_cancel₀ αQ_ne_zero, one_smul]
  unit' _ := by
    ext M x
    refine Prod.ext ?_ (ext_tw _ _ ?_)
    · change αQ⁻¹ • (αQ • x.1 - 0) = x.1
      rw [sub_zero, smul_smul, inv_mul_cancel₀ αQ_ne_zero, one_smul]
    · change αQ⁻¹ • (0 - σ αQ • un x.2) = un x.2
      rw [σ_αQ, zero_sub, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ αQ_ne_zero, one_smul]
  counit _ := by
    ext M x
    rfl
  counit' _ := by
    ext M x
    rfl
  assoc _ := by
    ext M y
    refine Prod.ext ?_ (ext_tw _ _ ?_)
    · exact assoc_aux y.1.1.1 (un (un y.1.2).2) (un (un y.2).2).1 (un (un y.2).1.2)
    · exact assoc_aux (un y.2).1.1 (un (un (un y.2).2).2) (un y.1.2).1 (un y.1.1.2)
  coassoc _ := by
    ext M x
    rfl
  frobenius _ := by
    ext M x
    refine Prod.ext (Prod.ext rfl (ext_tw _ _ ?_)) (ext_tw _ _ (Prod.ext rfl (ext_tw _ _ ?_)))
    · exact frob_aux (un x.2).1 (un x.1.2)
    · exact frob_aux x.1.1 (un (un x.2).2)
  needle _ := by
    ext M x
    refine Prod.ext ?_ (ext_tw _ _ ?_)
    · change αQ⁻¹ • (x.1 - x.1) = 0
      rw [sub_self, smul_zero]
    · change αQ⁻¹ • (un x.2 - un x.2) = 0
      rw [sub_self, smul_zero]
  barbell _ := by
    ext M x
    rfl
  forcing s f g hfg := by
    obtain rfl : s = 0 := Subsingleton.elim _ _
    ext M x
    refine Prod.ext ?_ (ext_tw _ _ ?_)
    · exact forcing_aux f g hfg x.1
    · exact forcing_aux' f (un x.2)

/-- `D_Q` for `A₁` over `ℚ` (`Q`-boxes multiply on every module). -/
abbrev localizedQ : realA1.LocalizedDiagrammaticCategory cs₁ where
  toDiagrammaticHeckeModel := heckeQ
  boxQ := boxQ1
  boxQ_algebraMap _ := rfl

/-- The identity of `D_Q`, as a generator-preserving functor `D_Q → D_Q`. -/
def idGen : CoxeterMatrix.Realization.GeneratorFunctor heckeQ.gens localizedQ.gens id
    (AlgHom.id ℚ R₁) where
  functor := 𝟭 CQ
  objIso _ := Iso.refl _
  map_box _ := by
    simp
  map_startDot _ := by
    simp
  map_endDot _ := by
    simp
  map_merge _ := by
    simp
  map_split _ := by
    simp
  map_vertex s t hst := (hst (Subsingleton.elim s t)).elim

end Localized

section LocalizedFunctorA1

local notation "R₁" => SymmetricAlgebra ℚ (Dual ℚ ℚ)
local notation "Q₁" => FractionRing (SymmetricAlgebra ℚ (Dual ℚ ℚ))

/-- `R ⊗ R → Q ⊗ Q`. -/
abbrev locHom : R₁ ⊗[ℚ] R₁ →+* Q₁ ⊗[ℚ] Q₁ :=
  Algebra.TensorProduct.map (IsScalarTower.toAlgHom ℚ R₁ Q₁) (IsScalarTower.toAlgHom ℚ R₁ Q₁)

theorem locHom_surj (b : Q₁ ⊗[ℚ] Q₁) :
    ∃ r s : R₁ ⊗[ℚ] R₁, IsUnit (locHom s) ∧ b * locHom s = locHom r := by
  induction b using TensorProduct.induction_on with
  | zero => exact ⟨0, 1, by simp, by simp⟩
  | tmul q q' =>
    obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R₁) q
    obtain ⟨⟨r', s'⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R₁) q'
    refine ⟨r ⊗ₜ r', (s : R₁) ⊗ₜ (s' : R₁), ?_, ?_⟩
    · exact isUnit_tmul (IsLocalization.map_units Q₁ s) (IsLocalization.map_units Q₁ s')
    · change _ * (algebraMap R₁ Q₁ s ⊗ₜ algebraMap R₁ Q₁ s') =
        algebraMap R₁ Q₁ r ⊗ₜ algebraMap R₁ Q₁ r'
      rw [Algebra.TensorProduct.tmul_mul_tmul, IsLocalization.mk'_spec, IsLocalization.mk'_spec]
  | add x y hx hy =>
    obtain ⟨r, s, hs, h⟩ := hx
    obtain ⟨r', s', hs', h'⟩ := hy
    refine ⟨r * s' + r' * s, s * s', by rw [map_mul]; exact hs.mul hs', ?_⟩
    rw [map_add, map_mul, map_mul, map_mul, ← h, ← h']
    ring

attribute [local instance] CategoryTheory.endofunctorMonoidalCategory
open scoped ModuleCat

/-- The `Q`-module `Q`. -/
abbrev QQ : ModuleCat.{0} Q₁ := ModuleCat.of Q₁ Q₁

theorem boxNat_one (M : ModuleCat.{0} Q₁) : (boxNat 1).app M = 𝟙 M :=
  ModuleCat.hom_ext (LinearMap.ext fun x ↦ one_smul Q₁ x)

theorem boxNat_mul (q q' : Q₁) (M : ModuleCat.{0} Q₁) :
    (boxNat (q * q')).app M = (boxNat q').app M ≫ (boxNat q).app M :=
  ModuleCat.hom_ext (LinearMap.ext fun x ↦ mul_smul q q' x)

theorem boxNat_add (q q' : Q₁) (M : ModuleCat.{0} Q₁) :
    (boxNat (q + q')).app M = (boxNat q).app M + (boxNat q').app M :=
  ModuleCat.hom_ext (LinearMap.ext fun x ↦ add_smul q q' x)

theorem boxNat_zero (M : ModuleCat.{0} Q₁) : (boxNat 0).app M = 0 :=
  ModuleCat.hom_ext (LinearMap.ext fun x ↦ zero_smul Q₁ x)

theorem boxNat_rat (c : ℚ) (M : ModuleCat.{0} Q₁) :
    (boxNat (algebraMap ℚ Q₁ c)).app M = c • 𝟙 M :=
  ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)

/-- `Q` acting on `Z(Q)` on the left (through the `Q`-module structure of `Z(Q)`). -/
def leftAct (N : ModuleCat.{0} Q₁) : Q₁ →ₐ[ℚ] Module.End Q₁ N where
  toFun q := q • LinearMap.id
  map_one' := one_smul _ _
  map_mul' q q' := LinearMap.ext fun x ↦ mul_smul q q' x
  map_zero' := zero_smul _ _
  map_add' q q' := add_smul q q' _
  commutes' _ := LinearMap.ext fun _ ↦ rfl

/-- `Q` acting on `Z(Q)` on the right (through `Z` applied to `q · - : Q → Q`). -/
def rightAct (Z : CQ) : Q₁ →ₐ[ℚ] Module.End Q₁ (Z.obj.obj QQ) where
  toFun q := (Z.obj.map ((boxNat q).app QQ)).hom
  map_one' := by rw [boxNat_one]; exact congrArg ModuleCat.Hom.hom (Z.obj.map_id QQ)
  map_mul' q q' := by rw [boxNat_mul, Z.obj.map_comp]; rfl
  map_zero' := by rw [boxNat_zero, Z.obj.map_zero]; rfl
  map_add' q q' := by rw [boxNat_add, Z.obj.map_add]; rfl
  commutes' c := by
    rw [boxNat_rat, Functor.map_smul]
    exact congrArg (fun g ↦ (c • g).hom) (Z.obj.map_id QQ)

/-- `Q ⊗ Q` acting on `Z(Q)`. -/
def actQQ (Z : CQ) : Q₁ ⊗[ℚ] Q₁ →ₐ[ℚ] Module.End Q₁ (Z.obj.obj QQ) :=
  Algebra.TensorProduct.lift (leftAct _) (rightAct Z) fun q q' ↦
    LinearMap.ext fun x ↦ ((rightAct Z q').map_smul q x).symm

theorem actQQ_tmul (Z : CQ) (q q' : Q₁) (x : Z.obj.obj QQ) :
    actQQ Z (q ⊗ₜ q') x = q • (Z.obj.map ((boxNat q').app QQ)).hom x := rfl

/-- `F_Q(Z) = Z(Q)` as a `Q ⊗ Q`-module. -/
def FQObj (Z : CQ) : Type := Z.obj.obj QQ

instance (Z : CQ) : AddCommGroup (FQObj Z) := inferInstanceAs (AddCommGroup (Z.obj.obj QQ))

instance (Z : CQ) : Module (Q₁ ⊗[ℚ] Q₁) (FQObj Z) :=
  Module.compHom (Z.obj.obj QQ) (actQQ Z).toRingHom

theorem FQObj_smul (Z : CQ) (t : Q₁ ⊗[ℚ] Q₁) (x : FQObj Z) :
    t • x = (actQQ Z t (show Z.obj.obj QQ from x) : FQObj Z) := rfl

theorem app_actQQ {Z Z' : CQ} (η : Z ⟶ Z') (t : Q₁ ⊗[ℚ] Q₁) (x : Z.obj.obj QQ) :
    (η.hom.app QQ).hom (actQQ Z t x) = actQQ Z' t ((η.hom.app QQ).hom x) := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]; exact map_zero _
  | tmul q q' =>
    rw [actQQ_tmul, actQQ_tmul, map_smul]
    congr 1
    exact congrArg (fun g ↦ g.hom x) (η.hom.naturality ((boxNat q').app QQ))
  | add t t' ht ht' =>
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply]
    exact (map_add _ _ _).trans (congrArg₂ (· + ·) ht ht')

/-- `η : Z → Z'` evaluated at `Q`, a map of `Q ⊗ Q`-modules. -/
def FQMap {Z Z' : CQ} (η : Z ⟶ Z') : FQObj Z →ₗ[Q₁ ⊗[ℚ] Q₁] FQObj Z' where
  toFun x := (η.hom.app QQ).hom x
  map_add' x y := map_add (η.hom.app QQ).hom x y
  map_smul' t x := app_actQQ η t x

/-- `F_Q : D_Q → Q ⊗ Q`-modules, `Z ↦ Z(Q)`. -/
def FQ : CQ ⥤ ModuleCat.{0} (Q₁ ⊗[ℚ] Q₁) where
  obj Z := ModuleCat.of _ (FQObj Z)
  map η := ModuleCat.ofHom (FQMap η)
  map_id _ := rfl
  map_comp _ _ := rfl

instance FQ_additive : FQ.Additive where
  map_add := rfl

/-- `F : D → R ⊗ R`-modules for `D = D_Q`: `F_Q` restricted along `R ⊗ R → Q ⊗ Q`. -/
def FR : CQ ⥤ ModuleCat.{0} (R₁ ⊗[ℚ] R₁) := FQ ⋙ ModuleCat.restrictScalars locHom

instance : IsIso (ModuleCat.extendRestrictScalarsAdj.{0} locHom).counit :=
  have := isIso_counit locHom locHom_surj
  NatIso.isIso_of_isIso_app _

/-- `F_Q` sends a `Q`-box `q` to `q ⊗ 1`. -/
theorem FQ_map_boxQ (q : Q₁) :
    (FQ.map (localizedQ.boxQ q : 𝟙_ localizedQ.C ⟶ 𝟙_ localizedQ.C) :
      FQ.obj (𝟙_ localizedQ.C) ⟶ FQ.obj (𝟙_ localizedQ.C)) =
      (q ⊗ₜ[ℚ] (1 : Q₁)) • 𝟙 (FQ.obj (𝟙_ localizedQ.C)) :=
  ModuleCat.hom_ext (LinearMap.ext fun x ↦ by
    exact congrArg (fun y : Q₁ ↦ q • y) (one_smul Q₁ (show Q₁ from x)).symm)

end LocalizedFunctorA1

end CoxeterMatrix.StandardWitness

namespace CoxeterMatrix

open StandardWitness

/-- The braid move `sts ↦ tst` of `A₂` (`m_st = 3`), an edge of `Γ_{sts}`.
Catalogue: rt-def-rex-move. -/
def braidMove_prepWitness : (CoxeterMatrix.A 2).BraidMove := braidMoveA2

/-- The vertex `sts` (a reduced expression of length 3) of the rex graph `Γ_{sts}` of `A₂`.
Catalogue: rt-def-rex-move. -/
def rexGraph_prepWitness : cs₂.RexGraph (cs₂.wordProd [0, 1, 0]) := rexSTS

/-- `D_0^std` for `A₂` (`W = S₃`) over `ℚ`: objects `W`, `Hom(x, y) = ℚ` iff `x = y`.
Catalogue: rt-def-diagrammatic-category-d-0-std. -/
def stdZero_prepWitness : CoxeterMatrix.StandardDiagrammaticCategoryZero (CoxeterMatrix.A 2) ℚ :=
  zero cs₂ (1 : (CoxeterMatrix.A 2).Group →* (ℚ →ₐ[ℚ] ℚ)) (algebraMap ℚ ℚ).injective

/-- `D^std` for `A₁` over `ℚ`, realized as `StdBim`: `Hom(R_x, R_y) = R` iff `x = y`.
Catalogue: rt-def-diagrammatic-category-d-std-standard-bimodules. -/
def stdCat_prepWitness : realA1.StandardDiagrammaticCategory cs₁ := std cs₁ realA1

/-- `D_0^std` for `A₁` over `ℚ`, generated by standard graphs: every map `B_x → B_y` is a multiple
of caps and cups in context.
Catalogue: rt-def-diagrammatic-category-d-0-std. -/
def stdGraphZero_prepWitness : (CoxeterMatrix.A 1).StandardGraphCategoryZero ℚ := stdGraphZeroA1

/-- `F^std : D^std → StdBim` for `A₁` over `ℚ`: `x ↦ R_x`, `f ↦ f · -`.
Catalogue: rt-con-functor-f-std-d-std-stdbim. -/
def stdFunctorA1_prepWitness : realA1.StandardFunctor stdCat_prepWitness := stdF cs₁ realA1

/-- `D_Q` for `A₁` over `ℚ`: the Bott–Samelson functors `M ↦ M ⊕ M^s` (`B_s = Q ⊕ Q_s`) on
`Q`-modules, with dots, trivalent vertices and `Q`-boxes.
Catalogue: rt-con-d-q-localized-functor-f-q. -/
def localizedA1_prepWitness : realA1.LocalizedDiagrammaticCategory cs₁ := localizedQ

attribute [local instance] CategoryTheory.endofunctorMonoidalCategory in
/-- `F_Q : D_Q → BSBim_Q` for `A₁` over `ℚ`: `F_Q(Z) = Z(Q)` with `Q ⊗ Q` acting by
`(q ⊗ q') · n = q · Z(q' · -)(n)`, so `F_Q(B_s) = Q ⊕ Q_s` and a `Q`-box `q` acts by `q ⊗ 1`;
`L = id` and `F = F_Q|_{R ⊗ R}` (`D` is `D_Q` read over `R`).
Catalogue: rt-con-d-q-localized-functor-f-q. -/
def localizedFunctorA1_prepWitness :
    CoxeterMatrix.Realization.LocalizedFunctor (D := heckeQ) localizedA1_prepWitness FR where
  localization := idGen
  functor := FQ
  additive := FQ_additive
  baseChange := Functor.leftUnitor FQ ≪≫ (Functor.rightUnitor FQ).symm ≪≫
    Functor.isoWhiskerLeft FQ
      (asIso (ModuleCat.extendRestrictScalarsAdj.{0} locHom).counit).symm ≪≫
    (Functor.associator _ _ _).symm
  map_boxQ := FQ_map_boxQ

/-- A vertex of `Γ_w` is an expression of length `ℓ(w)`. Catches a rex graph whose vertices are
arbitrary (not necessarily reduced) expressions for `w`.
Catalogue: rt-def-rex-move. -/
theorem _root_.CoxeterSystem.RexGraph.length_word {B : Type*} {M : CoxeterMatrix B} {W : Type*}
    [Group W] {cs : CoxeterSystem M W} {w : W} (x : cs.RexGraph w) :
    x.word.length = cs.length w := by
  have h : cs.length (cs.wordProd x.word) = x.word.length := x.reduced
  rw [x.prod] at h
  exact h.symm

/-- Every reduced expression `x` is a vertex of `Γ_{x̲}`, built from `x`, its reducedness and its
product. Catches a rex graph that does not record reducedness of its vertices.
Catalogue: rt-def-rex-move. -/
theorem _root_.CoxeterSystem.RexGraph.mk_word {B : Type*} {M : CoxeterMatrix B} {W : Type*}
    [Group W] {cs : CoxeterSystem M W} (x : List B) (hx : cs.IsReduced x) :
    (CoxeterSystem.RexGraph.mk x hx rfl : cs.RexGraph (cs.wordProd x)).word = x := rfl

/-- The `A₂` vertex `sts` of `Γ_{sts}` has length 3 = `ℓ(sts)`.
Catalogue: rt-def-rex-move. -/
theorem rexGraph_prepWitness_length : cs₂.length (cs₂.wordProd [0, 1, 0]) = 3 :=
  (CoxeterSystem.RexGraph.length_word rexGraph_prepWitness).symm

namespace Realization

variable {B : Type u} {M : CoxeterMatrix B} {k : Type u₁} {h : Type u₂} [CommRing k]
  [AddCommGroup h] [Module k h] [Module.Free k h] [Module.Finite k h] {P : M.Realization k h}
  {W : Type*} [Group W] {cs : CoxeterSystem M W}

local notation "𝓡" => SymmetricAlgebra k (Dual k h)

/-- The read-off `Φ(g)(1)` of an identity is `1`.
Catalogue: rt-con-functor-f-std-d-std-stdbim. -/
theorem StandardDiagrammaticCategory.coeff_id (D : P.StandardDiagrammaticCategory cs)
    (Φ : D.C ⥤ ModuleCat.{max u₁ u₂} (𝓡 ⊗[k] 𝓡))
    (e : ∀ x, Φ.obj (D.word x) ≅ ModuleCat.of _ (P.StandardBimodule cs (cs.wordProd x)))
    (y : List B) : D.coeff Φ e (𝟙 (D.word y)) = 1 := by
  unfold StandardDiagrammaticCategory.coeff
  rw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id]
  rfl

/-- The read-off `Φ(g)(1)` is multiplicative: `Φ(g ≫ g')(1) = Φ(g)(1) · Φ(g')(1)`, since a map
of `R`-bimodules `R_z → R_w` is left `R`-linear.
Catalogue: rt-con-functor-f-std-d-std-stdbim. -/
theorem StandardDiagrammaticCategory.coeff_comp (D : P.StandardDiagrammaticCategory cs)
    (Φ : D.C ⥤ ModuleCat.{max u₁ u₂} (𝓡 ⊗[k] 𝓡))
    (e : ∀ x, Φ.obj (D.word x) ≅ ModuleCat.of _ (P.StandardBimodule cs (cs.wordProd x)))
    {y z w : List B} (g : D.word y ⟶ D.word z) (g' : D.word z ⟶ D.word w) :
    D.coeff Φ e (g ≫ g') = D.coeff Φ e g * D.coeff Φ e g' := by
  have key : (e y).inv ≫ Φ.map (g ≫ g') ≫ (e w).hom =
      ((e y).inv ≫ Φ.map g ≫ (e z).hom) ≫ ((e z).inv ≫ Φ.map g' ≫ (e w).hom) := by
    simp only [Functor.map_comp, Category.assoc, Iso.hom_inv_id_assoc]
  unfold StandardDiagrammaticCategory.coeff
  rw [key]
  generalize (e y).inv ≫ Φ.map g ≫ (e z).hom = G₀
  generalize (e z).inv ≫ Φ.map g' ≫ (e w).hom = G
  obtain ⟨c, hc0⟩ : ∃ c : 𝓡, G₀.hom (1 : 𝓡) = c := ⟨_, rfl⟩
  change G.hom (G₀.hom (1 : 𝓡)) = (show 𝓡 from G₀.hom (1 : 𝓡)) * (show 𝓡 from G.hom (1 : 𝓡))
  rw [hc0]
  have hc : (show P.StandardBimodule cs (cs.wordProd z) from c) =
      (c ⊗ₜ[k] (1 : 𝓡)) • (show P.StandardBimodule cs (cs.wordProd z) from (1 : 𝓡)) := by
    change c = Algebra.TensorProduct.productMap (AlgHom.id k 𝓡) (P.polyAction cs _)
      (c ⊗ₜ[k] 1) * 1
    rw [Algebra.TensorProduct.productMap_apply_tmul, AlgHom.id_apply, map_one, mul_one, mul_one]
  conv_lhs => rw [hc, LinearMap.map_smul]
  change Algebra.TensorProduct.productMap (AlgHom.id k 𝓡) (P.polyAction cs _) (c ⊗ₜ[k] 1) *
    (show 𝓡 from G.hom (1 : 𝓡)) = (show 𝓡 from c) * (show 𝓡 from G.hom (1 : 𝓡))
  rw [Algebra.TensorProduct.productMap_apply_tmul, AlgHom.id_apply, map_one, mul_one]

/-- `F^std` sends the cup to the map sending the 1-tensor to the 1-tensor (the inverse of the
cap, which does by `coeff_cap`).
Catalogue: rt-con-functor-f-std-d-std-stdbim. -/
theorem StandardFunctor.coeff_cup {D : P.StandardDiagrammaticCategory cs}
    (F : P.StandardFunctor D) (s : B) :
    D.coeff F.functor F.objIso (y := []) (z := [s, s])
      (StandardGraphs.cupOf D.obj D.cap s) = 1 := by
  have hid : (StandardGraphs.cupOf D.obj D.cap s ≫ StandardGraphs.capOf D.obj D.cap s :
      D.word [] ⟶ D.word []) = 𝟙 (D.word []) := by
    show ((D.cap s).inv ≫ D.obj s ◁ (ρ_ (D.obj s)).inv) ≫ D.obj s ◁ (ρ_ (D.obj s)).hom ≫
      (D.cap s).hom = 𝟙 (𝟙_ D.C)
    rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.inv_hom_id]
  have hcap : D.coeff F.functor F.objIso (y := [s, s]) (z := [])
      (StandardGraphs.capOf D.obj D.cap s) = 1 := F.coeff_cap s
  calc D.coeff F.functor F.objIso (y := []) (z := [s, s]) (StandardGraphs.cupOf D.obj D.cap s)
      = D.coeff F.functor F.objIso (StandardGraphs.cupOf D.obj D.cap s) *
          D.coeff F.functor F.objIso (y := [s, s]) (z := [])
            (StandardGraphs.capOf D.obj D.cap s) := by rw [hcap, mul_one]
    _ = D.coeff F.functor F.objIso (y := []) (z := [])
          (StandardGraphs.cupOf D.obj D.cap s ≫ StandardGraphs.capOf D.obj D.cap s) :=
        (D.coeff_comp F.functor F.objIso _ _).symm
    _ = 1 := by rw [hid, D.coeff_id]

/-- Dictionary for `R_x ⊗_R R_y ≅ R_{xy}`, `1 ⊗ 1 ↦ 1` (p. 25), with the library's `R_x` (left
action by multiplication, right action twisted by `x`): the map `(m, n) ↦ m · x(n)` is balanced
over `R` (`m · r ⊗ n = m ⊗ r · n`), left `R`-linear in `m` and right `R`-linear in `n` into
`R_{xy}`, and sends the 1-tensor to `1`; a polynomial `c` in the middle region is read on the left
as `x(c)`, which is the value that `coeff_ctx` asks of `id_x ⊗ g ⊗ id_w`.
Catalogue: rt-con-functor-f-std-d-std-stdbim. -/
theorem StandardFunctor.tensor_standardBimodule (x y : W) (m n r a b c : 𝓡) :
    (show 𝓡 from ((1 : 𝓡) ⊗ₜ[k] r) • (show P.StandardBimodule cs x from m)) *
        P.polyAction cs x n =
      m * P.polyAction cs x
        (show 𝓡 from (r ⊗ₜ[k] (1 : 𝓡)) • (show P.StandardBimodule cs y from n)) ∧
    (show 𝓡 from (a ⊗ₜ[k] (1 : 𝓡)) • (show P.StandardBimodule cs x from m)) *
        P.polyAction cs x n =
      (show 𝓡 from (a ⊗ₜ[k] (1 : 𝓡)) •
        (show P.StandardBimodule cs (x * y) from m * P.polyAction cs x n)) ∧
    m * P.polyAction cs x (show 𝓡 from ((1 : 𝓡) ⊗ₜ[k] b) • (show P.StandardBimodule cs y from n)) =
      (show 𝓡 from ((1 : 𝓡) ⊗ₜ[k] b) •
        (show P.StandardBimodule cs (x * y) from m * P.polyAction cs x n)) ∧
    (1 : 𝓡) * P.polyAction cs x 1 = 1 ∧
    (1 : 𝓡) * P.polyAction cs x (show 𝓡 from (c ⊗ₜ[k] (1 : 𝓡)) •
      (show P.StandardBimodule cs y from (1 : 𝓡))) = P.polyAction cs x c := by
  have hmul : ∀ f, P.polyAction cs (x * y) f = P.polyAction cs x (P.polyAction cs y f) := by
    intro f
    change P.polyAction cs (x * y) f = ((P.polyAction cs x).comp (P.polyAction cs y)) f
    congr 1
    apply SymmetricAlgebra.algHom_ext
    refine LinearMap.ext fun φ ↦ ?_
    show P.polyAction cs (x * y) (SymmetricAlgebra.ι k _ φ) =
      P.polyAction cs x (P.polyAction cs y (SymmetricAlgebra.ι k _ φ))
    simp only [Realization.polyAction, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply]
    congr 1
    refine LinearMap.ext fun v ↦ ?_
    simp only [mul_inv_rev, map_mul, LinearMap.dualMap_apply, End.mul_apply]
  have hs : ∀ (z : W) (a b f : 𝓡), (show 𝓡 from (a ⊗ₜ[k] b) • (show P.StandardBimodule cs z from f))
      = a * P.polyAction cs z b * f := by
    intro z a b f
    change Algebra.TensorProduct.productMap (AlgHom.id k 𝓡) (P.polyAction cs z) (a ⊗ₜ[k] b) * f = _
    rw [Algebra.TensorProduct.productMap_apply_tmul, AlgHom.id_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hs, hs]; simp only [map_one, map_mul, mul_one]; ring
  · rw [hs, hs]; simp only [map_one, mul_one]; ring
  · rw [hs, hs]; simp only [map_mul, hmul, one_mul]; ring
  · rw [map_one, one_mul]
  · rw [hs]; simp only [map_one, mul_one, one_mul]

end Realization

end CoxeterMatrix

end

