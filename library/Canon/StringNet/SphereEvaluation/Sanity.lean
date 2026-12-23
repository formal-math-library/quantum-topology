import Canon.Lemmas.StringNet.LabelNatural
import Canon.Lemmas.StringNet.SphereCompose
import Canon.Lemmas.StringNet.SphereLoop
import Canon.Lemmas.StringNet.SphereValues
import Canon.Lemmas.StringNet.SphericalFusion
import Canon.Lemmas.TensorCat.VecG.CharacterPivotal
import Canon.Lemmas.TensorCat.VecG.Fusion
import Canon.Lemmas.TensorCat.VecG.ScalarDimSum
import Canon.Lemmas.TuraevViro.SmallManifolds
import Canon.StringNet.Loop.Sanity
import Canon.StringNet.SphereEvaluation

/-!
# Tests for the evaluation of coloured graphs on the sphere

* The empty graph evaluates to one.
* A loop coloured by any object evaluates to its dimension, so the loop coloured by all simple
  objects weighted by their dimensions evaluates to the sum of the squares of the dimensions.
* A vertex whose legs form a simple object other than the unit kills the graph.
* Erasing an edge, which puts the composite of two vertices in place of the pair, keeps the
  number.
* The evaluation is linear in the colour of each vertex, and isomorphic colours of the strands
  give the same number.
* A strand may be pulled across a vertex of the decomposition, Lemma 3.7 of the source, and every
  functional for which this holds is a multiple of the evaluation.
* A closed loop with an endomorphism on it, added to a graph, multiplies its value by the trace.
* A strand may be cut, relation (3.1) of the source: the value is the sum over the simple objects
  and dual bases, weighted by the dimensions.
* On the sphere with one vertex and a loop, in the graded vector spaces of a group with the sign
  pivotal structure of a character, a loop evaluates to the value of the character.
* Every functional on the string-net space of the sphere with value one at the empty graph is
  the evaluation.
-/

namespace StringNet.SphereEvaluationSanity

universe w v u

open CategoryTheory MonoidalCategory Autonomous TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F : Type} [Finite D] (M : CombinatorialMapB D V E F) (hM : M.HasGenus 0)
  (o : Orientation M) (base : {b : F → D // ∀ f, M.face (b f) = f})

/-- The evaluation of the empty graph is one. -/
theorem sphereEvaluation_emptyNet :
    sphereEvaluation k M hM o base (toClosed k C M o base.1 (emptyNet k M o base.1)) = 1 :=
  graphEvaluation_empty k M hM o base

/-- A loop evaluates to the dimension of its colour. -/
theorem sphereEvaluation_loop (p : V) (A : C) :
    let G : Graph C M o base.1 :=
      ⟨fun _ => 𝟙_ C, fun f => (unitWordIso o.1 (walk M (base.1 f))).inv⟩
    sphereEvaluation k M hM o base (toClosed k C M o base.1
        (mk k M o base.1 (graphWithLoops C o base.1 (loopAt p A) G).1
          (graphWithLoops C o base.1 (loopAt p A) G).2)) =
      PivotalCategoryB.scalarDim k A :=
  graphEvaluation_loop k M hM o base p A

/-- The evaluation is the only functional with value one at the empty graph. -/
theorem sphereEvaluation_unique (φ : closedSpace k C M o base.1 →ₗ[k] k)
    (h : φ (toClosed k C M o base.1 (emptyNet k M o base.1)) = 1) :
    φ = sphereEvaluation k M hM o base :=
  (existsUnique_sphereFunctional k hM (isTrivialNet_emptyNet k (C := C) M o base.1)).unique h
    (sphereEvaluation_emptyNet k M hM o base)

/-- Isomorphic colours of the strands give the same number. -/
theorem sphereEvaluation_iso {X Y : E → C} (e : ∀ i, X i ≅ Y i)
    (φ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base.1 X f) :
    sphereEvaluation k M hM o base
        (toClosed k C M o base.1 (mk k M o base.1 Y fun f => φ f ≫ wordMap M o base.1 e f)) =
      sphereEvaluation k M hM o base (toClosed k C M o base.1 (mk k M o base.1 X φ)) :=
  graphEvaluation_wordMap k M hM o base e φ

/-- The loop coloured by all simple objects, weighted by their dimensions, evaluates to the sum
of the squares of the dimensions. -/
theorem sphereEvaluation_weightedLoop (p : V) :
    let G : Graph C M o base.1 :=
      ⟨fun _ => 𝟙_ C, fun f => (unitWordIso o.1 (walk M (base.1 f))).inv⟩
    (∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out *
        sphereEvaluation k M hM o base (toClosed k C M o base.1
          (mk k M o base.1 (graphWithLoops C o base.1 (loopAt p i.out) G).1
            (graphWithLoops C o base.1 (loopAt p i.out) G).2))) =
      ∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2 :=
  finsum_scalarDim_mul_graphEvaluation_loop k M hM o base p

/-- A graph with a vertex whose legs form a simple object other than the unit evaluates to
zero. -/
theorem sphereEvaluation_vanish (X : E → C) (φ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base.1 X f)
    (f : F) {S : C} [Simple S] (e : boundaryWord M o base.1 X f ≅ S)
    (hS : IsEmpty (𝟙_ C ≅ S)) :
    sphereEvaluation k M hM o base (toClosed k C M o base.1 (mk k M o base.1 X φ)) = 0 :=
  graphEvaluation_eq_zero_of_iso_simple k M hM o base X φ f e hS

/-- Composition of two vertices along the strand between them keeps the number. -/
theorem sphereEvaluation_composition {D' V' E' F' : Type} [Finite D']
    {M' : CombinatorialMapB D' V' E' F'} (hM' : M'.HasGenus 0) {ι : D' → D} {d : D}
    {o' : Orientation M'} {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}
    (h : M.IsEdgeErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
    (hd : base.1 (M.face d) = d) (hd' : base.1 (M.face (M.flip d)) = M.flip d)
    (hb : ∀ f, ι (base'.1 f) = (M.rot⁻¹ * M.flip) d ∨
      base.1 (M.face (ι (base'.1 f))) = ι (base'.1 f)) (x : space k C M o base.1) :
    sphereEvaluation k M' hM' o' base'
        (toClosed k C M' o' base'.1 (eraseEdgeNet k C h ho hd hd' hb base'.2 x)) =
      sphereEvaluation k M hM o base (toClosed k C M o base.1 x) :=
  sphereEvaluation_eraseEdgeNet k hM hM' h ho hd hd' hb x

/-- Lemma 3.7 of the source: a strand may be pulled across a vertex of the decomposition.  A loop
around the vertex of the dart `d₀` that is joined to the strand across `d₀` by an endomorphism `φ`
may be closed on that strand. -/
theorem sphereEvaluation_coupon (A : C) (G : Graph C M o base.1) (d₀ : D)
    (φ : ((loopAt (M.vert d₀) A (M.vert d₀))ᘁ : C) ⊗ leg M o G.1 d₀ ⟶
      ((loopAt (M.vert d₀) A (M.vert d₀))ᘁ : C) ⊗ leg M o G.1 d₀) :
    sphereEvaluation k M hM o base (toClosed k C M o base.1
        (couponMk k o base.1 (loopAt (M.vert d₀) A)
          (fun d => η_ (loopAt (M.vert d₀) A (M.vert ((M.rot⁻¹ * M.flip) d))) _) G.1 G.2
          (couponAt o (loopAt (M.vert d₀) A) G.1 d₀ φ))) =
      sphereEvaluation k M hM o base (toClosed k C M o base.1 (mk k M o base.1 G.1 fun f =>
        G.2 f ≫ listMap (legAt o G.1 d₀ (traceLeft _ _ φ)) (walk M (base.1 f)))) :=
  congrArg _ (LoopSanity.toClosed_couponMk k M o base.1
    (LoopSanity.mem_walk_base_face M base.1 base.2 d₀) A G φ)

/-- Lemma 3.7 and Corollary 3.8 of the source: a functional on the string-net space of the sphere
without the vertices for which strands may be pulled across the vertices is a multiple of the
evaluation. -/
theorem eq_smul_sphereEvaluation (χ : space k C M o base.1 →ₗ[k] k)
    (h : ∀ (A : C) (G : Graph C M o base.1) (d₀ : D)
      (φ : ((loopAt (M.vert d₀) A (M.vert d₀))ᘁ : C) ⊗ leg M o G.1 d₀ ⟶
        ((loopAt (M.vert d₀) A (M.vert d₀))ᘁ : C) ⊗ leg M o G.1 d₀),
      χ (couponMk k o base.1 (loopAt (M.vert d₀) A)
          (fun d => η_ (loopAt (M.vert d₀) A (M.vert ((M.rot⁻¹ * M.flip) d))) _) G.1 G.2
          (couponAt o (loopAt (M.vert d₀) A) G.1 d₀ φ)) =
        χ (mk k M o base.1 G.1 fun f =>
          G.2 f ≫ listMap (legAt o G.1 d₀ (traceLeft _ _ φ)) (walk M (base.1 f)))) :
    χ = χ (emptyNet k M o base.1) •
      (sphereEvaluation k M hM o base ∘ₗ toClosed k C M o base.1) := by
  obtain ⟨χ', hχ, -⟩ := LoopSanity.existsUnique_comp_toClosed k M o base.1 base.2 χ
    fun A G d₀ φ _ => h A G d₀ φ
  have hc : χ' (toClosed k C M o base.1 (emptyNet k M o base.1)) = χ (emptyNet k M o base.1) :=
    LinearMap.congr_fun hχ _
  have hu := sphereEvaluation_unique k M hM o base
    (χ' + (1 - χ (emptyNet k M o base.1)) • sphereEvaluation k M hM o base)
    (by simp [sphereEvaluation_emptyNet k M hM o base, hc])
  rw [← hχ]
  refine LinearMap.ext fun x => ?_
  have hx := LinearMap.congr_fun hu (toClosed k C M o base.1 x)
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.comp_apply, hc]
    at hx ⊢
  linear_combination hx

omit [IsAlgClosed k] [CharZero k] [IsSpherical C] [IsFusion k C] in
/-- The class of a coloured graph is linear in an endomorphism on one strand. -/
theorem exists_linearMap_strand (X : E → C) (ψ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base.1 X f)
    (e₀ : E) : ∃ T : (X e₀ ⟶ X e₀) →ₗ[k] space k C M o base.1, T (𝟙 _) = mk k M o base.1 X ψ ∧
      ∀ (Y : E → C) (p : ∀ x, X x ⟶ Y x) (q : ∀ x, Y x ⟶ X x),
        (∀ x, x ≠ e₀ → p x ≫ q x = 𝟙 (X x)) → T (p e₀ ≫ q e₀) = mk k M o base.1 Y fun f => ψ f ≫
          listMap (fun d => BasicSanity.carried (o.1 d) (p (M.edge d)) (q (M.edge d)))
            (walk M (base.1 f)) := by
  classical
  let Ψ : MixedSpace k M o base.1 X X := PiTensorProduct.tprod k fun f =>
    ψ f ≫ listMap (fun d => signedToMixed (o.1 d) (X (M.edge d))) (walk M (base.1 f))
  let A := (mixedSpaceMapMultilinear k M o base.1 base.2 X X X X fun x => 𝟙 (X x)).toLinearMap
    (fun x => 𝟙 (X x)) e₀
  have hA (a : X e₀ ⟶ X e₀) : A a = mixedSpaceMap k M o base.1
      (Function.update (fun x => 𝟙 (X x)) e₀ a) (fun x => 𝟙 (X x)) := rfl
  refine ⟨graphClass k M o base.1 X ∘ₗ LinearMap.applyₗ Ψ ∘ₗ A, ?_, fun Y p q hne => ?_⟩
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, hA, Function.update_eq_self,
      mixedSpaceMap_id, mk_eq_graphClass]
    rfl
  · have hg : Function.update (fun x => 𝟙 (X x)) e₀ (p e₀ ≫ q e₀) = fun x => p x ≫ q x := by
      funext x
      by_cases hx : x = e₀
      · subst hx
        rw [Function.update_self]
      · rw [Function.update_of_ne hx, hne x hx]
    have h := BasicSanity.graphClass_mixedSpaceMap_slide (k := k) p
      (mixedSpaceMap k M o base.1 q (fun x => 𝟙 (X x)) Ψ)
    simp only [← LinearMap.comp_apply, mixedSpaceMap_comp, Category.comp_id,
      Category.id_comp] at h
    simp only [LinearMap.comp_apply] at h
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hA, hg]
    refine (Eq.symm h).trans ?_
    rw [mixedSpaceMap_tprod, graphClass_tprod]
    congr 1
    funext f
    simp only [Category.assoc, ← listMap_comp]
    congr 2
    funext d
    exact BasicSanity.signedToMixed_comp_mixedMap_comp_toSource _ _ _

/-- Relation (3.1) of the source: a strand may be cut.  Let the colours `Y j` of the strand across
`e₀` run through the simple objects, with dual bases `q j i`, `p j i` of the morphisms to and from
the colour `X e₀` for the trace.  Then the sum of the values of the graphs in which this strand is
coloured by `Y j`, weighted by the dimensions, is the value of the graph. -/
theorem sphereEvaluation_cut {J : Type*} [Fintype J] (e₀ : E) {X : E → C} {Y : J → E → C}
    (hY : IsSplittingFamily k fun j => Y j e₀)
    {ι : J → Type*} [∀ j, Fintype (ι j)] (p : ∀ j, ι j → ∀ x, X x ⟶ Y j x)
    (q : ∀ j, ι j → ∀ x, Y j x ⟶ X x) (hne : ∀ j i x, x ≠ e₀ → p j i x ≫ q j i x = 𝟙 (X x))
    (hb : ∀ j, TensorNetwork.IsDualPair
      (StateSum.tracePairing (StateSum.scalarTraceForm k) (Y j e₀) (X e₀))
      (fun i => q j i e₀) fun i => p j i e₀)
    (ψ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base.1 X f) :
    ∑ j, PivotalCategoryB.scalarDim k (Y j e₀) * ∑ i, sphereEvaluation k M hM o base
        (toClosed k C M o base.1 (mk k M o base.1 (Y j) fun f => ψ f ≫
          listMap (fun d => BasicSanity.carried (o.1 d) (p j i (M.edge d)) (q j i (M.edge d)))
            (walk M (base.1 f)))) =
      sphereEvaluation k M hM o base (toClosed k C M o base.1 (mk k M o base.1 X ψ)) := by
  obtain ⟨T, hT, hT'⟩ := exists_linearMap_strand k M o base X ψ e₀
  have h := StateSum.sum_tr_id_smul_sum_comp (StateSum.scalarTraceForm k) hY (X e₀)
    (fun j i => q j i e₀) (fun j i => p j i e₀) hb
  simp only [StateSum.scalarTraceForm_id k (IsFusion.unit_end (k := k) (C := C))] at h
  rw [← hT, ← h]
  simp only [map_sum, map_smul, smul_eq_mul, hT' _ _ _ (hne _ _)]

omit [IsAlgClosed k] [CharZero k] in
/-- The partial trace of an endomorphism of the loop alone is its trace. -/
theorem traceLeft_whiskerRight (A Z : C) (f : A ⟶ A) :
    traceLeft A Z (fᘁ ▷ Z) = PivotalCategoryB.scalarTrace k f • 𝟙 Z := by
  have h : η_ A (Aᘁ : C) ≫ A ◁ fᘁ ≫ pivotalEvaluation A =
      PivotalCategoryB.scalarTrace k f • 𝟙 (𝟙_ C) := by
    rw [coevaluation_comp_rightAdjointMate_assoc, pivotalEvaluation, ← comp_whiskerRight_assoc]
    exact (IsSpherical.leftTrace_eq_rightTrace f).symm.trans
      (endScalar_smul_id_eq (IsFusion.unit_end (k := k) (C := C)) _).symm
  calc
    _ = (λ_ Z).inv ≫ (η_ A (Aᘁ : C) ≫ A ◁ fᘁ ≫ pivotalEvaluation A) ▷ Z ≫ (λ_ Z).hom := by
      dsimp only [traceLeft]
      monoidal
    _ = _ := by
      rw [h, MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp, Linear.comp_smul,
        Category.id_comp, Iso.inv_hom_id]

/-- The value of a disjoint union: a closed loop with an endomorphism `f` on it, added to a graph
around a vertex of the decomposition, multiplies its value by the trace of `f`. -/
theorem sphereEvaluation_disjointLoop (A : C) (G : Graph C M o base.1) (d₀ : D)
    (f : loopAt (M.vert d₀) A (M.vert d₀) ⟶ loopAt (M.vert d₀) A (M.vert d₀)) :
    sphereEvaluation k M hM o base (toClosed k C M o base.1
        (couponMk k o base.1 (loopAt (M.vert d₀) A)
          (fun d => η_ (loopAt (M.vert d₀) A (M.vert ((M.rot⁻¹ * M.flip) d))) _) G.1 G.2
          (couponAt o (loopAt (M.vert d₀) A) G.1 d₀ (fᘁ ▷ leg M o G.1 d₀)))) =
      PivotalCategoryB.scalarTrace k f *
        sphereEvaluation k M hM o base (toClosed k C M o base.1 (mk k M o base.1 G.1 G.2)) := by
  classical
  rw [sphereEvaluation_coupon, traceLeft_whiskerRight k,
    mk_comp_listMap_legAt_smul o base.1 base.2, legAt_id, map_smul, map_smul, smul_eq_mul]
  simp only [listMap_id, Category.comp_id]

open CombinatorialMapB (loopSphere) in
open TuraevViro (hasGenus_loopSphere) in
/-- A concrete evaluation: on the sphere with one vertex and one loop edge, in the category of
`ℤˣ`-graded vector spaces with the pivotal structure of the sign character, which is spherical
fusion, the loop coloured by the simple object of degree `-1` evaluates to `-1`, and the empty
graph to `1`. -/
theorem sphereEvaluation_loopSphere_sign :
    let ω : groupCohomology.mulCocycles₃ ℤˣ ℂˣ := 1
    let χ : ℤˣ →* ℂˣ := Units.map (Int.castRingHom ℂ).toMonoidHom
    letI : PivotalCategoryB (VecG ℂ ω) := VecG.characterPivotal χ
    letI : IsSpherical (VecG ℂ ω) := VecG.isSpherical_characterPivotal_of_sq_eq_one χ
      fun g => by rw [← map_mul, Int.units_mul_self, map_one]
    let base : {b : Fin 2 → Fin 2 // ∀ f, loopSphere.face (b f) = f} := ⟨id, by decide⟩
    let G : Graph (VecG ℂ ω) loopSphere loopSphereOrientation base.1 :=
      ⟨fun _ => 𝟙_ (VecG ℂ ω),
        fun f => (unitWordIso loopSphereOrientation.1 (walk loopSphere (base.1 f))).inv⟩
    let ev := sphereEvaluation ℂ (C := VecG ℂ ω) loopSphere hasGenus_loopSphere
      loopSphereOrientation base
    ev (toClosed ℂ (VecG ℂ ω) loopSphere loopSphereOrientation base.1
        (mk ℂ loopSphere loopSphereOrientation base.1
          (graphWithLoops (VecG ℂ ω) loopSphereOrientation base.1
            (loopAt 0 (VecG.single ℂ ω (-1))) G).1
          (graphWithLoops (VecG ℂ ω) loopSphereOrientation base.1
            (loopAt 0 (VecG.single ℂ ω (-1))) G).2)) = -1 ∧
      ev (toClosed ℂ (VecG ℂ ω) loopSphere loopSphereOrientation base.1
        (emptyNet ℂ loopSphere loopSphereOrientation base.1)) = 1 := by
  intro ω χ
  let _ : PivotalCategoryB (VecG ℂ ω) := VecG.characterPivotal χ
  have : IsSpherical (VecG ℂ ω) := VecG.isSpherical_characterPivotal_of_sq_eq_one χ
    fun g => by rw [← map_mul, Int.units_mul_self, map_one]
  intro base G ev
  refine ⟨(sphereEvaluation_loop ℂ loopSphere hasGenus_loopSphere loopSphereOrientation base 0
    (VecG.single ℂ ω (-1))).trans ?_, sphereEvaluation_emptyNet ℂ loopSphere hasGenus_loopSphere
      loopSphereOrientation base⟩
  rw [VecG.characterPivotal_scalarDim_single]
  simp [χ]

end StringNet.SphereEvaluationSanity
