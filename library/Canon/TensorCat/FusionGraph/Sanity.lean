import Canon.Lemmas.FSymbol.OfSimples
import Canon.Lemmas.GradedLines.Deloop
import Canon.Lemmas.Ostrik.EdgeData
import Canon.Lemmas.QuantumSl2.VerlindeFusion
import Canon.Lemmas.Semisimple.FullImage
import Canon.Lemmas.TensorCat.ActionAdjunction
import Canon.Lemmas.TensorCat.ActionWitnesses
import Canon.Lemmas.TensorCat.FiniteLength
import Canon.Lemmas.TensorCat.FusionCoeffValues
import Canon.PrincipalGraph.Dynkin
import Canon.QuantumSl2.SpinHalf
import Canon.TensorCat.FusionGraph
import Canon.Lemmas.CategoryTheory.Monoidal.SelfActionLinear
import Canon.Lemmas.TensorCat.VecFusion
import Canon.TensorCat.Basic.Sanity
import Canon.TensorCat.ModuleCategory

/-!
# Tests for fusion graphs

* the entries count the summands: `X ⊙ L v` is a finite sum of listed simples, `L w` occurring
  `A v w` times in every such decomposition;
* the graph is determined up to a bijection of the indexing types;
* it is symmetric for a self-dual object on a semisimple module category;
* on the Verlinde category of quantum `sl₂` at level `K` acting on itself, the object of spin one
  half gives the path with `K + 1` vertices;
* tensoring with the line of degree `1` permutes the lines graded by `ZMod 3` cyclically;
* edges go from `L` to the constituents of `X ⊙ L`, not the other way;
* a plane gives two loops at the one simple vector space, which has to be indexed once, and no
  other object may be indexed;
* a table that leaves out a simple object is no fusion graph;
* there is none on the category of all vector spaces, which is not semisimple, none for an action
  that is not linear, and none when a simple object has more endomorphisms than scalars, where the
  dimension of the morphisms is not the multiplicity.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Semisimple MonoidalCategory
  MonoidalLeftAction GradedLines QuantumSl2

namespace TensorCat.FusionGraphSanity

universe w v₁ u₁ v₂ u₂ z

/-- The entries are multiplicities: `X ⊙ L v` is a finite direct sum of the listed simple objects,
and in every such decomposition exactly `A v w` summands are of type `L w`. -/
theorem entry_eq_card {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
    {X : C} {V : Type z} [DecidableEq V] {A : V → V → ℕ} (h : IsFusionGraph k M X A) :
    ∃ L : V → M, (∀ v, Simple (L v)) ∧ (∀ v, Nonempty (Decomposition L (X ⊙ₗ L v))) ∧
      ∀ (v w : V) (D : Decomposition L (X ⊙ₗ L v)),
        A v w = Fintype.card {j : Fin D.n // D.idx j = w} := by
  obtain ⟨hss, -, -, L, hL, -, hex, ⟨o, h1⟩, hA⟩ := h
  refine ⟨L, hL, fun v => ?_, fun v w D => ?_⟩
  · obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := hss.isSemisimpleObject (X ⊙ₗ L v)
    choose σ hσ using fun j => hex (S j) (hS j)
    let φ := fun j => (hσ j).some
    refine ⟨⟨n, σ, fun j => (φ j).inv ≫ b.ι j ≫ e.inv, fun j => e.hom ≫ b.π j ≫ (φ j).hom,
      fun j => by simp, fun j j' hjj' => by simp [bicone_ι_π_ne_assoc b hjj'], ?_⟩⟩
    calc ∑ j, (e.hom ≫ b.π j ≫ (φ j).hom) ≫ (φ j).inv ≫ b.ι j ≫ e.inv
        = e.hom ≫ (∑ j, b.π j ≫ b.ι j) ≫ e.inv := by
          simp [Preadditive.comp_sum, Preadditive.sum_comp]
      _ = 𝟙 _ := by rw [IsBilimit.total hb]; simp
  · rw [← hA]
    have nz : ∀ i, 𝟙 (L i) ≠ 0 := fun i => haveI := hL i; id_nonzero (L i)
    exact D.finrank_hom_to o (fun i f =>
      ((finrank_eq_one_iff_of_nonzero' _ (nz i)).1 (h1 i) f).imp fun _ h => h.symm) nz w

/-- Two fusion graphs of one object differ by a bijection of the vertices. -/
theorem unique {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
    {X : C} {V W : Type z} {A : V → V → ℕ} {B : W → W → ℕ} (hA : IsFusionGraph k M X A)
    (hB : IsFusionGraph k M X B) : ∃ e : V ≃ W, ∀ v w, A v w = B (e v) (e w) := by
  obtain ⟨-, -, -, L, hL, hLi, hLs, -, hLA⟩ := hA
  obtain ⟨-, -, -, K, hK, hKi, hKs, -, hKB⟩ := hB
  choose f hf using fun v => hKs (L v) (hL v)
  choose g hg using fun w => hLs (K w) (hK w)
  refine ⟨⟨f, g, fun v => (hLi _ _ ⟨(hf v).some ≪≫ (hg (f v)).some⟩).symm,
    fun w => (hKi _ _ ⟨(hg w).some ≪≫ (hf (g w)).some⟩).symm⟩, fun v w => ?_⟩
  change A v w = B (f v) (f w)
  rw [← hLA, ← hKB]
  exact (Linear.homCongr k ((actionLeft M X).mapIso (hf v).some) (hf w).some).finrank_eq

/-- The fusion graph of a self-dual object on a semisimple module category is symmetric. -/
theorem symmetric_of_selfDual {k : Type w} [Field k] [IsAlgClosed k] {C : Type u₁}
    [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C] {M : Type u₂}
    [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M] [ActionLinear k C M]
    [IsLocallyFinite k M] [IsSemisimple M] (X : C) [ExactPairing X X] {V : Type z}
    {A : V → V → ℕ} (h : IsFusionGraph k M X A) (v w : V) : A v w = A w v := by
  obtain ⟨-, hadd, -, L, hL, hi, hs, -, hA⟩ := h
  have o := FSymbol.homOrthogonal_of_simple (k := k) L hL hi
  have sL : ∀ i (f : L i ⟶ L i), ∃ r : k, f = r • 𝟙 (L i) := fun i f =>
    haveI := hL i
    FSymbol.exists_eq_smul_id_of_simple (L i) f
  have nL : ∀ i, 𝟙 (L i) ≠ 0 := fun i => haveI := hL i; id_nonzero (L i)
  have dL := FSymbol.nonempty_decomposition_of_simple (k := k) L hs
  have : (actionLeft M X).Additive := hadd
  have : (actionLeft M X).Linear k :=
    ⟨fun {_ _} f r => ActionLinear.actionHomRight_smul r X f⟩
  rw [← hA, ← hA]
  exact Ostrik.finrank_map_comm (TensorCat.actionLeftAdjunction M X X) o sL nL dL v w

/-- At level `K` the Verlinde category acting on itself has the path with `K + 1` vertices as the
fusion graph of the object of spin one half. -/
theorem isFusionGraph_spinHalf {K : ℕ} (hK : 1 ≤ K) (s : ℂˣ)
    (hs : IsPrimitiveRoot ((s : ℂ) ^ 4) (K + 2)) :
    IsFusionGraph ℂ (VerlindeCat s) (VerlindeCat.spinHalf s)
      (PointedGraph.dynkinTypeA (K + 1)).adj := by
  have hℓ : 2 ≤ K + 2 := by omega
  let W : Fin (K + 1) → VerlindeCat s := fun c => VerlindeCat.weylSeq hℓ hs c
  have o := VerlindeCat.homOrthogonal_weylSeq hℓ hs K rfl
  have sW : ∀ c (f : W c ⟶ W c), ∃ r : ℂ, f = r • 𝟙 (W c) :=
    fun c f => VerlindeCat.end_weylSeq hℓ hs c f
  have nW := VerlindeCat.id_weylSeq_ne_zero hℓ hs K rfl
  have dW := VerlindeCat.nonempty_decomposition_weylSeq hℓ hs K rfl
  obtain ⟨hss, hsimple, hinj, hex⟩ := isSemisimple_of_forall_decomposition (k := ℂ) o sW nW dW
  refine ⟨hss, inferInstance, inferInstance, W, hsimple, hinj, hex, ⟨o, fun c =>
    (finrank_eq_one_iff_of_nonzero' _ (nW c)).2 fun f => (sW c f).imp fun _ h => h.symm⟩,
    fun v w => ?_⟩
  refine ((dW (VerlindeCat.fundamental s ⊗ W v)).some.finrank_hom_comm o sW nW w).trans
    ((VerlindeCat.finrank_hom_weylSeq_fundamental_tensor hℓ hs K rfl w v (by omega)
      (by omega)).trans ?_)
  simp only [PointedGraph.dynkinTypeA, PointedGraph.ofSimpleGraph, SimpleGraph.adjMatrix_apply,
    SimpleGraph.fromRel_adj]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd ⟨fun e => by subst e; omega, by omega⟩ h2
  · rcases h2 with ⟨-, h3 | h3⟩ <;> omega
  · rfl

/-- The rational lines graded by `ZMod n`, with the trivial bicharacter. -/
abbrev Line (n : ℕ) : Type := Lines (0 : ZMod n →+ ZMod n →+ Additive ℚˣ)

/-- Morphisms between lines: one dimension in equal degrees, none otherwise. -/
theorem finrank_line_hom {n : ℕ} (a b : Line n) :
    Module.finrank ℚ (a ⟶ b) = if a.deg = b.deg then 1 else 0 := by
  by_cases h : a.deg = b.deg
  · rw [if_pos h]
    let e : (a ⟶ b) ≃ₗ[ℚ] ℚ :=
      { toFun := Lines.scalar
        invFun := Lines.ofScalar h
        map_add' := Lines.scalar_add
        map_smul' := fun r f => Lines.scalar_smul r f
        left_inv := fun f => Lines.hom_ext (Lines.scalar_ofScalar h _)
        right_inv := fun x => Lines.scalar_ofScalar h x }
    exact e.finrank_eq.trans (Module.finrank_self ℚ)
  · rw [if_neg h]
    have : Subsingleton (a ⟶ b) := ⟨fun f g => Lines.hom_ext
      ((Lines.scalar_eq_zero f h).trans (Lines.scalar_eq_zero g h).symm)⟩
    exact Module.finrank_zero_of_subsingleton

/-- Lines of different degrees are not isomorphic. -/
theorem deg_eq_of_iso {n : ℕ} {a b : Line n} (e : a ≅ b) : a.deg = b.deg := by
  by_contra h
  have h1 := congrArg Lines.scalar e.hom_inv_id
  rw [Lines.scalar_comp, Lines.scalar_eq_zero e.hom h, zero_mul, Lines.scalar_id] at h1
  exact zero_ne_one h1

/-- Every line is simple, so the lines form a semisimple category. -/
theorem isSemisimple_line (n : ℕ) : IsSemisimple (Line n) :=
  ⟨fun X => haveI := Lines.simple X; IsSemisimpleObject.of_simple X⟩

/-- Lines have only scalars as endomorphisms, and none between different degrees. -/
theorem split_line (n : ℕ) : HomOrthogonal (fun a : ZMod n => (Lines.of _ a : Line n)) ∧
    ∀ a : ZMod n, Module.finrank ℚ ((Lines.of _ a : Line n) ⟶ Lines.of _ a) = 1 :=
  ⟨fun _ _ h => ⟨fun f g => Lines.hom_ext
    ((Lines.scalar_eq_zero f h).trans (Lines.scalar_eq_zero g h).symm)⟩,
    fun _ => (finrank_line_hom _ _).trans (if_pos rfl)⟩

/-- Tensoring with the line of degree `1` moves degree `a` to degree `1 + a`. -/
theorem isFusionGraph_shift :
    IsFusionGraph ℚ (Line 3) (Lines.of (0 : ZMod 3 →+ ZMod 3 →+ Additive ℚˣ) 1)
      (fun a b : ZMod 3 => if 1 + a = b then 1 else 0) :=
  ⟨isSemisimple_line 3, inferInstance, inferInstance, fun a => Lines.of _ a,
    fun _ => Lines.simple _, fun _ _ ⟨e⟩ => deg_eq_of_iso e,
    fun m _ => ⟨m.deg, ⟨Iso.refl _⟩⟩, split_line 3, fun _ _ => finrank_line_hom _ _⟩

/-- The endofunctor that sends every line to degree `0` puts an edge from every vertex to `0`,
and not from `0` to every vertex. -/
theorem isFusionGraph_collapse :
    IsFusionGraph ℚ (Line 2) (EndoAct.of (relabel (0 : ZMod 2 →+ ZMod 2 →+ Additive ℚˣ) fun _ => 0))
        (fun _ w : ZMod 2 => if w = 0 then 1 else 0) ∧
      ¬ IsFusionGraph ℚ (Line 2) (EndoAct.of (relabel (0 : ZMod 2 →+ ZMod 2 →+ Additive ℚˣ) fun _ => 0))
        (fun v _ : ZMod 2 => if v = 0 then 1 else 0) := by
  refine ⟨⟨isSemisimple_line 2, ⟨fun {_ _ _ _} => Lines.hom_ext rfl⟩,
    ⟨fun _ _ => Lines.hom_ext rfl⟩, fun a => Lines.of _ a, fun _ => Lines.simple _,
    fun _ _ ⟨e⟩ => deg_eq_of_iso e, fun m _ => ⟨m.deg, ⟨Iso.refl _⟩⟩, split_line 2,
    fun v w => ?_⟩, ?_⟩
  · exact (finrank_line_hom _ _).trans (if_congr eq_comm rfl rfl)
  · rintro ⟨-, -, -, L, -, -, -, -, hA⟩
    have hf : ∀ v w, Module.finrank ℚ
        (EndoAct.of (relabel (0 : ZMod 2 →+ ZMod 2 →+ Additive ℚˣ) fun _ => 0) ⊙ₗ L v ⟶ L w) =
        if 0 = (L w).deg then 1 else 0 := fun v w => finrank_line_hom _ _
    have h0 := (hA 0 0).symm.trans (hf 0 0)
    have h1 := (hA 1 0).symm.trans (hf 1 0)
    exact one_ne_zero (h0.trans h1.symm)

/-- A plane gives two loops at the line. -/
theorem isFusionGraph_plane :
    IsFusionGraph ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.of ℚ (Fin 2 → ℚ))
      (fun _ _ : Unit => 2) := by
  refine ⟨fgModuleCat_isSemisimple, inferInstance, inferInstance, fun _ => 𝟙_ _,
    fun _ => fgModuleCat_simple_unit ℚ, fun _ _ _ => rfl,
    fun m _ => ⟨(), fgModuleCat_simple_iso_unit ℚ m⟩,
    ⟨fun _ _ h => absurd rfl h, fun _ => finrank_fgModuleCat_unit_end ℚ⟩, fun _ _ => ?_⟩
  let e : (FGModuleCat.of ℚ (Fin 2 → ℚ) ⟶ 𝟙_ (FGModuleCat.{0} ℚ)) ≃ₗ[ℚ]
      ((Fin 2 → ℚ) →ₗ[ℚ] ℚ) :=
    InducedCategory.homLinearEquiv.trans ModuleCat.homLinearEquiv
  exact ((Linear.homCongr ℚ (ρ_ (FGModuleCat.of ℚ (Fin 2 → ℚ))) (Iso.refl _)).trans e).finrank_eq
    |>.trans (by simp)

/-- The line may not be indexed twice. -/
theorem not_isFusionGraph_repeated :
    ¬ IsFusionGraph ℚ (FGModuleCat.{0} ℚ) (𝟙_ (FGModuleCat.{0} ℚ)) (fun _ _ : Fin 2 => 1) := by
  rintro ⟨-, -, -, L, hL, hi, -, -, -⟩
  have := hL 0
  have := hL 1
  exact absurd (hi 0 1 ⟨(fgModuleCat_simple_iso_unit ℚ (L 0)).some ≪≫ (fgModuleCat_simple_iso_unit ℚ (L 1)).some.symm⟩)
    (by decide)

/-- The zero space may not be indexed. -/
theorem not_isFusionGraph_zero :
    ¬ IsFusionGraph ℚ (FGModuleCat.{0} ℚ) (𝟙_ (FGModuleCat.{0} ℚ))
      (fun v w : Fin 2 => if v = 0 ∧ w = 0 then 1 else 0) := by
  rintro ⟨-, -, -, L, hL, hi, -, -, -⟩
  have := hL 0
  have := hL 1
  exact absurd (hi 0 1 ⟨(fgModuleCat_simple_iso_unit ℚ (L 0)).some ≪≫ (fgModuleCat_simple_iso_unit ℚ (L 1)).some.symm⟩)
    (by decide)

/-- A simple object may not be left out. -/
theorem not_isFusionGraph_partial :
    ¬ IsFusionGraph ℚ (Line 2) (𝟙_ (Line 2)) (fun _ _ : Unit => 1) := by
  rintro ⟨-, -, -, L, -, -, hs, -, -⟩
  obtain ⟨_, ⟨e⟩⟩ := hs (Lines.of _ 0) (Lines.simple _)
  obtain ⟨_, ⟨e'⟩⟩ := hs (Lines.of _ 1) (Lines.simple _)
  exact absurd (deg_eq_of_iso (e ≪≫ e'.symm)) (by decide)

/-- The category of all vector spaces is not semisimple, so it has no fusion graph, although the
line is its only simple object, with the scalars as endomorphisms. -/
theorem not_isFusionGraph_moduleCat :
    ¬ IsFusionGraph ℚ (ModuleCat.{0} ℚ) (𝟙_ (ModuleCat.{0} ℚ)) (fun _ _ : Unit => 1) :=
  fun h => BasicSanity.not_isSemisimple_moduleCat_field ℚ h.1

/-- The endofunctor of the lines that cubes every scalar. -/
def cube (n : ℕ) : Line n ⥤ Line n where
  obj X := X
  map f := ⟨Lines.scalar f ^ 3, fun h => by rw [Lines.scalar_eq_zero f h]; simp⟩
  map_id _ := Lines.hom_ext (one_pow 3)
  map_comp _ _ := Lines.hom_ext (mul_pow _ _ 3)

/-- An action that is not linear has no fusion graph, although it fixes every simple object. -/
theorem not_isFusionGraph_cube :
    ¬ IsFusionGraph ℚ (Line 1) (EndoAct.of (cube 1)) (fun _ _ : ZMod 1 => 1) := by
  rintro ⟨-, h, -⟩
  have h1 := congrArg Lines.scalar
    (h.map_add (X := Lines.of _ 0) (Y := Lines.of _ 0) (f := 𝟙 _) (g := 𝟙 _))
  change ((1 : ℚ) + 1) ^ 3 = (1 : ℚ) ^ 3 + (1 : ℚ) ^ 3 at h1
  norm_num at h1

/-- The complex vector spaces as a real linear category. -/
@[instance_reducible]
def realLinear : Linear ℝ (FGModuleCat.{0} ℂ) where
  homModule X Y := Module.compHom (X ⟶ Y) (algebraMap ℝ ℂ)
  smul_comp _ _ _ r f g := Linear.smul_comp _ _ _ (algebraMap ℝ ℂ r) f g
  comp_smul _ _ _ f r g := Linear.comp_smul _ _ _ f (algebraMap ℝ ℂ r) g

/-- Over `ℝ` the complex line has two dimensions of endomorphisms: the unit takes it to one copy
of itself, and the dimension `2` of the morphisms is no multiplicity. -/
theorem not_isFusionGraph_real :
    letI := realLinear
    ¬ IsFusionGraph ℝ (FGModuleCat.{0} ℂ) (𝟙_ (FGModuleCat.{0} ℂ)) (fun _ _ : Unit => 2) := by
  let _ := realLinear
  rintro ⟨-, -, -, L, hL, -, -, ⟨-, h1⟩, hA⟩
  have h2 := (Linear.homCongr ℝ (λ_ (L ())) (Iso.refl (L ()))).finrank_eq
  exact absurd ((hA () ()).symm.trans (h2.trans (h1 ()))) (by decide)

end TensorCat.FusionGraphSanity

end
