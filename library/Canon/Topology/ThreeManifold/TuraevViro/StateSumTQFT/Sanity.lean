import Canon.GroupCohomology.DijkgraafWittenSymbol
import Canon.Lemmas.TensorCat.FibonacciSixJ
import Canon.Topology.ThreeManifold.TuraevViro.StateSumTQFT
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.LinearCombination

open CategoryTheory MonoidalCategory ClosedOrientedManifold FusionRule
open scoped Matrix

noncomputable section

universe u v

namespace SixjStateSum.Sanity

open FusionRule.Fibonacci

open OrderedTriangulation

/-- The fusion rule of a group, the colour of the product first. -/
abbrev groupRule (G : Type*) [Group G] [DecidableEq G] (c a b : G) : ℕ :=
  DijkgraafWitten.fusionMultiplicity a b c

/-- The empty complex `⊥` in `ℝ⁰` has no vertices. -/
instance isEmpty_vertices_bot :
    IsEmpty (⊥ : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 0))).vertices :=
  ⟨fun v => by
    have h := v.2
    rw [Geometry.SimplicialComplex.mem_vertices, Geometry.SimplicialComplex.faces_bot] at h
    exact h⟩

/-- The empty ordered triangulation of the empty space (the empty complex in `ℝ⁰`). -/
def emptyTriangulation : OrderedTriangulation PEmpty.{u + 1} where
  N := 0
  complex := ⊥
  finite_faces := by simp only [Geometry.SimplicialComplex.faces_bot, Set.finite_empty]
  homeo := @Homeomorph.empty _ _ _ _
    ⟨fun x => by simpa only [Geometry.SimplicialComplex.space_bot,
      Set.mem_empty_iff_false] using x.2⟩ inferInstance
  vertexOrder := LinearOrder.lift' (isEmptyElim : _ → ℕ) fun v => isEmptyElim v

/-- The empty triangulation has no vertices. -/
theorem emptyTriangulation_card : emptyTriangulation.{u}.card = 0 :=
  @Fintype.card_eq_zero _ _ isEmpty_vertices_bot

/-- The empty triangulation has no simplices. -/
instance emptyTriangulation.isEmpty (k : ℕ) : IsEmpty (emptyTriangulation.{u}.Simplex k) :=
  ⟨fun σ => (Fin.cast emptyTriangulation_card (σ.1 0)).elim0⟩

/-- The (only) orientation of the empty triangulation. -/
def emptyOrientation : emptyTriangulation.{u}.Orientation :=
  ⟨fun _ => 1, fun σ => isEmptyElim σ⟩

/-- Degenerate case: the state sum of the empty 3-manifold is `1`, for any data
(`v = 0`, one empty colouring, empty products), as the TQFT value `Z(∅) = 1` requires. -/
theorem stateSum_empty {I K : Type*} [Fintype I] [Field K] (N : I → I → I → ℕ)
    (W : ∀ a b c d : I, Matrix (LeftLabel N a b c d) (RightLabel N a b c d) K)
    (W' : ∀ a b c d : I, Matrix (RightLabel N a b c d) (LeftLabel N a b c d) K) (μ : I → K) :
    emptyTriangulation.{u}.stateSum N emptyOrientation W W' μ = 1 := by
  simp only [stateSum, emptyTriangulation_card, pow_zero, inv_one, Finset.univ_unique,
    Finset.univ_eq_empty, Finset.prod_empty, Fin.isValue, Finset.sum_const, Finset.card_singleton,
    one_smul, mul_one]

/-- Characterisation in its easiest instance: one colour, `N = 1`, constant 6j-symbol `z`,
constant inverse symbol `z'`, `μ = c`. The state sum of any ordered triangulation is
`(c²)^{-v} · c^{#edges} · Π_σ (z if σ is positively oriented, z' otherwise)`. -/
theorem stateSum_unit {K : Type*} [Field K] {M : Type u} [TopologicalSpace M]
    (T : OrderedTriangulation M) (o : T.Orientation) (c z z' : K) :
    T.stateSum (fun _ _ _ : Unit => 1) o (fun _ _ _ _ => Matrix.of fun _ _ => z)
        (fun _ _ _ _ => Matrix.of fun _ _ => z') (fun _ => c) =
      ((c ^ 2) ^ T.card)⁻¹ * (c ^ Fintype.card (T.Simplex 1) *
        ∏ σ : T.Simplex 3, if o.sign σ = 1 then z else z') := by
  have : ∀ ℓ : T.Simplex 1 → Unit,
      Unique (∀ t, Fin (T.mult (fun _ _ _ : Unit => 1) ℓ t)) :=
    fun _ => inferInstanceAs (Unique (∀ _ : T.Simplex 2, Fin 1))
  simp only [OrderedTriangulation.stateSum, Fintype.sum_unique, Finset.prod_const,
    Finset.card_univ, Matrix.of_apply]

/-- The unitary convention `W' = Wᴴ`: with one colour and constant 6j-symbol `z`, a negatively
oriented tetrahedron weighs `star z`. -/
theorem stateSum_unit_conjTranspose {K : Type*} [Field K] [StarRing K] {M : Type u}
    [TopologicalSpace M] (T : OrderedTriangulation M) (o : T.Orientation) (c z : K) :
    T.stateSum (fun _ _ _ : Unit => 1) o (fun _ _ _ _ => Matrix.of fun _ _ => z)
        (fun a b c d => (Matrix.of fun _ _ => z :
          Matrix (LeftLabel _ a b c d) (RightLabel _ a b c d) K)ᴴ) (fun _ => c) =
      ((c ^ 2) ^ T.card)⁻¹ * (c ^ Fintype.card (T.Simplex 1) *
        ∏ σ : T.Simplex 3, if o.sign σ = 1 then z else star z) := by
  have h : (fun a b c d => (Matrix.of fun _ _ => z :
      Matrix (LeftLabel (fun _ _ _ : Unit => 1) a b c d)
        (RightLabel (fun _ _ _ : Unit => 1) a b c d) K)ᴴ) =
      fun _ _ _ _ => Matrix.of fun _ _ => star z := by
    funext a b c d
    ext x y
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
  rw [h, stateSum_unit]

/-- The five unit vectors `e₀, …, e₄` of `ℝ⁵`. -/
def vtx : Fin 5 ↪ EuclideanSpace ℝ (Fin 5) :=
  ⟨fun i => EuclideanSpace.single i 1, fun i j h => by
    simpa only [PiLp.single_eq_same, PiLp.single_apply, left_eq_ite_iff, one_ne_zero, imp_false,
      Decidable.not_not] using congrArg (fun v : EuclideanSpace ℝ (Fin 5) => v i) h⟩

/-- `vtx` is the standard basis of `ℝ⁵`. -/
theorem coe_vtx : ⇑vtx = ⇑(EuclideanSpace.basisFun (Fin 5) ℝ).toBasis := by
  funext i
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  rfl

/-- The vertex set `{e₀, …, e₄}` is affinely independent. -/
theorem range_vtx_affineIndependent :
    AffineIndependent ℝ ((↑) : Set.range vtx → EuclideanSpace ℝ (Fin 5)) := by
  have : AffineIndependent ℝ vtx := by
    rw [coe_vtx]
    exact (EuclideanSpace.basisFun (Fin 5) ℝ).toBasis.linearIndependent.affineIndependent
  exact this.range

/-- The full vertex set of `Δ⁴`. -/
abbrev allVtx : Finset (EuclideanSpace ℝ (Fin 5)) := Finset.univ.map vtx

/-- A subset of the vertices of `Δ⁴`, as a set. -/
theorem coe_subset_range_vtx {s : Finset (EuclideanSpace ℝ (Fin 5))} (h : s ⊆ allVtx) :
    (s : Set (EuclideanSpace ℝ (Fin 5))) ⊆ Set.range vtx := by
  have : (allVtx : Set (EuclideanSpace ℝ (Fin 5))) = Set.range vtx := by
    simp only [allVtx, Finset.coe_map, Finset.coe_univ, Set.image_univ]
  rw [← this]
  exact_mod_cast h

/-- The simplicial complex `∂Δ⁴`: every nonempty proper subset of `{e₀, …, e₄}`.
-/
def boundaryFourSimplexComplex : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 5)) where
  faces := {s | s.Nonempty ∧ s ⊆ allVtx ∧ s ≠ allVtx}
  isRelLowerSet_faces := fun s hs => ⟨hs.1, fun t (hts : t ⊆ s) ht =>
    ⟨ht, hts.trans hs.2.1, fun h => hs.2.2 (hs.2.1.antisymm (h ▸ hts))⟩⟩
  indep hs := range_vtx_affineIndependent.mono (coe_subset_range_vtx hs.2.1)
  inter_subset_convexHull hs ht := by
    have hai : AffineIndependent ℝ ((↑) : allVtx → EuclideanSpace ℝ (Fin 5)) :=
      range_vtx_affineIndependent.mono (coe_subset_range_vtx subset_rfl)
    rw [hai.convexHull_inter hs.2.1 ht.2.1]

/-- The vertices of `∂Δ⁴` are `e₀, …, e₄`. -/
theorem range_vtx : Set.range vtx = boundaryFourSimplexComplex.vertices := by
  ext x
  change (∃ i, vtx i = x) ↔ ({x} : Finset _).Nonempty ∧ {x} ⊆ allVtx ∧ {x} ≠ allVtx
  simp only [Finset.singleton_subset_iff, ne_eq, Finset.singleton_nonempty, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨by simp only [allVtx, Finset.mem_map', Finset.mem_univ], fun h => ?_⟩
    simpa only [Finset.card_singleton, Finset.card_map, Finset.card_univ, Fintype.card_fin,
      OfNat.one_ne_ofNat] using congrArg Finset.card h
  · rintro ⟨h, -⟩
    simpa only [allVtx, Finset.mem_map, Finset.mem_univ, true_and] using h

/-- The index `i` of the vertex `eᵢ` of `∂Δ⁴`. -/
def vtxEquiv : boundaryFourSimplexComplex.vertices ≃ Fin 5 :=
  (Equiv.setCongr range_vtx.symm).trans (Equiv.ofInjective vtx vtx.injective).symm

/-- `eᵢ` has index `i`. -/
theorem vtxEquiv_vtx (i : Fin 5) (h : vtx i ∈ boundaryFourSimplexComplex.vertices) :
    vtxEquiv ⟨vtx i, h⟩ = i :=
  (Equiv.ofInjective vtx vtx.injective).symm_apply_eq.2 rfl

/-- The boundary of the 4-simplex, `∂Δ⁴ ⊂ ℝ⁵`, as an ordered triangulation of its
underlying space
(homeomorphic to `S³`), the vertices ordered `e₀ < ⋯ < e₄`. -/
def boundaryFourSimplex : OrderedTriangulation boundaryFourSimplexComplex.space where
  N := 5
  complex := boundaryFourSimplexComplex
  finite_faces := allVtx.powerset.finite_toSet.subset fun _ hs =>
    Finset.mem_coe.2 (Finset.mem_powerset.2 hs.2.1)
  homeo := Homeomorph.refl _
  vertexOrder := LinearOrder.lift' vtxEquiv vtxEquiv.injective

/-- `∂Δ⁴` has `5` vertices. -/
theorem boundaryFourSimplex_card : boundaryFourSimplex.card = 5 :=
  (@Fintype.card_congr _ _ (OrderedTriangulation.fintypeVertices _) _ vtxEquiv).trans
    (Fintype.card_fin 5)

/-- The vertices of `∂Δ⁴` in increasing order are `e₀, …, e₄`. -/
theorem boundaryFourSimplex_vertex (i : Fin boundaryFourSimplex.card) :
    boundaryFourSimplex.vertex i = vtx (Fin.cast boundaryFourSimplex_card i) := by
  let _ : LinearOrder boundaryFourSimplexComplex.vertices := boundaryFourSimplex.vertexOrder
  have hv : ∀ j, vtx j ∈ boundaryFourSimplexComplex.vertices := fun j => by
    rw [← range_vtx]
    exact ⟨j, rfl⟩
  let g : Fin boundaryFourSimplex.card → boundaryFourSimplexComplex.vertices :=
    fun j => ⟨vtx (Fin.cast boundaryFourSimplex_card j), hv _⟩
  have hg : StrictMono g := fun a b hab => by
    change vtxEquiv (g a) < vtxEquiv (g b)
    rw [vtxEquiv_vtx, vtxEquiv_vtx]
    exact hab
  have hgr : Set.range g = Set.univ := Set.eq_univ_of_forall fun v => by
    obtain ⟨j, hj⟩ : (v : EuclideanSpace ℝ (Fin 5)) ∈ Set.range vtx := by
      rw [range_vtx]
      exact v.2
    exact ⟨Fin.cast boundaryFourSimplex_card.symm j, Subtype.ext hj⟩
  let e := @monoEquivOfFin boundaryFourSimplexComplex.vertices
    (OrderedTriangulation.fintypeVertices boundaryFourSimplex) boundaryFourSimplex.vertexOrder _
    rfl
  have he : ⇑e = g := (e.strictMono.range_inj hg).1 (e.surjective.range_eq.trans hgr.symm)
  exact congrArg Subtype.val (congrFun he i)

/-- A strictly increasing `Fin 4 → Fin 5` omits exactly one vertex `k`: it is
`k.succAbove`. -/
theorem exists_eq_succAbove (s : Fin 4 → Fin 5) (hs : StrictMono s) :
    ∃ k : Fin 5, s = k.succAbove := by
  have key : ∀ a b c d : Fin 5, a < b → b < c → c < d →
      ∃ k : Fin 5, ![a, b, c, d] = k.succAbove := by
    decide +kernel
  have h01 := hs (show (0 : Fin 4) < 1 by decide)
  have h12 := hs (show (1 : Fin 4) < 2 by decide)
  have h23 := hs (show (2 : Fin 4) < 3 by decide)
  obtain ⟨k, hk⟩ := key _ _ _ _ h01 h12 h23
  refine ⟨k, funext fun i => ?_⟩
  rw [← hk]
  fin_cases i <;> rfl

/-- The boundary sign rule on `∂Δ⁴`, checked on the 5 × 5 pairs of tetrahedra. -/
theorem sign_coherent_succAbove : ∀ (k l : Fin 5) (i j : Fin 4), k.succAbove ≠ l.succAbove →
    k.succAbove ∘ i.succAbove = l.succAbove ∘ j.succAbove →
    (-1 : ℤˣ) ^ (∑ m, (k.succAbove m : ℕ)) * (-1) ^ (i : ℕ) =
      -((-1 : ℤˣ) ^ (∑ m, (l.succAbove m : ℕ)) * (-1) ^ (j : ℕ)) := by
  decide +kernel

/-- The boundary orientation of `∂Δ⁴`: the tetrahedron `σ = (σ₀ < σ₁ < σ₂ < σ₃)`
gets the sign
`(-1)^{σ₀ + σ₁ + σ₂ + σ₃}`, which is `(-1)^k` for `k` the vertex it omits; two
tetrahedra sharing a
triangle induce opposite orientations on it. -/
def boundaryFourSimplexOrientation : boundaryFourSimplex.Orientation where
  sign σ := (-1) ^ (∑ m, (σ.1 m : ℕ))
  sign_coherent σ τ i j hne h := by
    have hc := boundaryFourSimplex_card
    obtain ⟨k, hk⟩ := exists_eq_succAbove (Fin.cast hc ∘ σ.1) fun _ _ hab => σ.2.1 hab
    obtain ⟨l, hl⟩ := exists_eq_succAbove (Fin.cast hc ∘ τ.1) fun _ _ hab => τ.2.1 hab
    have hs : ∀ ρ : Fin 4 → Fin boundaryFourSimplex.card,
        ∑ m, (ρ m : ℕ) = ∑ m, ((Fin.cast hc ∘ ρ) m : ℕ) := fun _ => rfl
    rw [hs σ.1, hs τ.1, hk, hl]
    refine sign_coherent_succAbove k l i j (fun e => hne (Subtype.ext (funext fun m =>
      Fin.cast_injective hc (congrFun (hk.trans (e.trans hl.symm)) m)))) ?_
    rw [← hk, ← hl, Function.comp_assoc, Function.comp_assoc, h]

variable {K : Type v} [Field K] {C : OrientedBordismCategory.{u} 2}
  {S : DisjointUnionBraiding C}

/-- The topology of a closed 3-manifold `∅ → ∅` of `S`. -/
instance closedTopology (M : Cobordism (𝟙_ S.Cob) (𝟙_ S.Cob)) : TopologicalSpace M.W :=
  M.topologicalSpace

section SixJ

variable (k : Type v) [Field k] {B : Type*} [Category B] [Preadditive B] [Linear k B]
  [MonoidalCategory B]

/-- Test (the unit object): if `V = 𝟙` with every basis vector of `Hom(𝟙, 𝟙 ⊗ 𝟙)`
the unitor
`λ⁻¹`, the 6j-symbols of `B` are exactly the all-ones matrix (both recoupling vectors are
`λ⁻¹`
twice, equal by coherence). -/
theorem isSixjSymbolsOf_unit
    (β : ∀ a b c : Unit, Module.Basis (Fin (fusionRuleOf k (fun _ : Unit => 𝟙_ B) c a b)) k
      (𝟙_ B ⟶ 𝟙_ B ⊗ 𝟙_ B))
    (hβ : ∀ i, β () () () i = (λ_ (𝟙_ B)).inv)
    (W : ∀ a b c d : Unit, Matrix (LeftLabel (fusionRuleOf k fun _ : Unit => 𝟙_ B) a b c d)
      (RightLabel (fusionRuleOf k fun _ : Unit => 𝟙_ B) a b c d) k) :
    IsSixjSymbolsOf k (fun _ : Unit => 𝟙_ B) β W ↔ ∀ x y, W () () () () x y = 1 := by
  have hsub : Subsingleton (Fin (fusionRuleOf k (fun _ : Unit => 𝟙_ B) () () ())) :=
    ⟨fun i j => (β () () ()).injective ((hβ i).trans (hβ j).symm)⟩
  have hR : Subsingleton (RightLabel (fusionRuleOf k fun _ : Unit => 𝟙_ B) () () () ()) :=
    ⟨fun ⟨(), a, b⟩ ⟨(), a', b'⟩ => by
      rw [Subsingleton.elim a a', Subsingleton.elim b b']⟩
  have hcoh : (λ_ (𝟙_ B)).inv ≫ (λ_ (𝟙_ B)).inv ▷ 𝟙_ B =
      (λ_ (𝟙_ B)).inv ≫ 𝟙_ B ◁ (λ_ (𝟙_ B)).inv ≫ (α_ _ _ _).inv := by
    rw [leftUnitor_inv_whiskerRight, ← Category.assoc, leftUnitor_inv_naturality, Category.assoc]
  constructor
  · intro h x y
    have hx := h () () () () x
    rw [Fintype.sum_subsingleton _ y] at hx
    simp only [hβ] at hx
    have hx' := hcoh.symm.trans hx
    have hne :
        (λ_ (𝟙_ B)).inv ≫ 𝟙_ B ◁ (λ_ (𝟙_ B)).inv ≫ (α_ _ _ _).inv ≠ 0 := by
      intro h0
      apply (β () () ()).ne_zero y.2.1
      rw [hβ]
      have : (λ_ (𝟙_ B)).inv =
          ((λ_ (𝟙_ B)).inv ≫ 𝟙_ B ◁ (λ_ (𝟙_ B)).inv ≫ (α_ _ _ _).inv) ≫
          (α_ _ _ _).hom ≫ 𝟙_ B ◁ (λ_ (𝟙_ B)).hom := by
        simp only [Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp, Iso.inv_hom_id,
          whiskerLeft_id, Category.comp_id]
      rw [this, h0, Limits.zero_comp]
    have h1 : (1 - W () () () () x y) •
        ((λ_ (𝟙_ B)).inv ≫ 𝟙_ B ◁ (λ_ (𝟙_ B)).inv ≫
        (α_ _ _ _).inv) = 0 := by
      rw [sub_smul, one_smul, sub_eq_zero]
      exact hx'
    exact (sub_eq_zero.1 ((smul_eq_zero.1 h1).resolve_right hne)).symm
  · rintro h ⟨⟩ ⟨⟩ ⟨⟩ ⟨⟩ x
    rw [Fintype.sum_subsingleton _ ⟨(), x.2.1, x.2.2⟩, h, one_smul]
    simp only [hβ]
    exact hcoh

/-- Characterisation: when the right recoupling vectors are linearly independent (a basis, as in a
semisimple category), the 6j-symbols of `B` for `(V, β)` are unique. -/
theorem isSixjSymbolsOf_unique {I : Type*} [Fintype I] (V : I → B)
    (β : ∀ a b c : I, Module.Basis (Fin (fusionRuleOf k V c a b)) k (V c ⟶ V a ⊗ V b))
    (W W' : ∀ a b c d : I, Matrix (LeftLabel (fusionRuleOf k V) a b c d)
      (RightLabel (fusionRuleOf k V) a b c d) k)
    (hli : ∀ a b c d : I, LinearIndependent k fun y : RightLabel (fusionRuleOf k V) a b c d =>
      β a y.1 d y.2.1 ≫ V a ◁ β b c y.1 y.2.2 ≫ (α_ _ _ _).inv)
    (h : IsSixjSymbolsOf k V β W) (h' : IsSixjSymbolsOf k V β W') : W = W' := by
  funext a b c d
  ext x y
  have e := (h a b c d x).symm.trans (h' a b c d x)
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at e
  simp_rw [← sub_smul] at e
  exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 (hli a b c d) _ e y)

end SixJ

/-- For `C_Σ = Σ × [0, 1]` (the identity, `M = Σ × S¹`) the Turaev–Viro module is all of
`V(Σ)`:
the generalised kernel of the identity is zero. (The ⸢`∩ ker`⸣ reading would give `0`.) -/
theorem turaevViroModule_id (Z : RepresentationCat K S) (Y : S.Cob) :
    Nonempty (TuraevViroModule S Z (𝟙 Y) ≃ₗ[K] Z.toFunctor.obj Y) := by
  refine ⟨Submodule.quotEquivOfEqBot _ ?_⟩
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨n, hn⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 hx
  simpa only [Submodule.mem_bot, CategoryTheory.Functor.map_id, ModuleCat.hom_id, zero_smul,
    sub_zero, Module.End.id_pow, LinearMap.id_coe, id_eq] using hn

/-- For a nilpotent `V(C_Σ)` the Turaev–Viro module is zero: the generalised kernel is everything
(the plain kernel `ker V(C_Σ)` would not be). -/
theorem turaevViroModule_subsingleton_of_isNilpotent (Z : RepresentationCat K S) {Y : S.Cob}
    (CY : Y ⟶ Y) (hC : IsNilpotent (Z.toFunctor.map CY).hom) :
    Subsingleton (TuraevViroModule S Z CY) := by
  obtain ⟨n, hn⟩ := hC
  refine ⟨fun a b => ?_⟩
  induction a using Submodule.Quotient.induction_on with | _ a => ?_
  induction b using Submodule.Quotient.induction_on with | _ b => ?_
  refine (Submodule.Quotient.eq _).2 ((Module.End.mem_maxGenEigenspace _ _ _).2 ⟨n, ?_⟩)
  simp only [zero_smul, sub_zero, hn, LinearMap.zero_apply]

/-- The action of `V(C_Σ)` on the Turaev–Viro module of the identity cobordism is the identity.
-/
theorem turaevViroModule.action_id (Z : RepresentationCat K S) (Y : S.Cob) (x : Z.toFunctor.obj Y) :
    TuraevViroModule.action S Z (𝟙 Y) (Submodule.Quotient.mk x) = Submodule.Quotient.mk x := by
  simp only [TuraevViroModule.action, CategoryTheory.Functor.map_id, ModuleCat.hom_id,
    Submodule.mapQ_id, LinearMap.id_coe, id_eq]

/-- Characterisation: the tetrahedrally normalised symbols `W_{x,y} / (s_n s_m)` of a set of
6j-symbols satisfy the `μ`-weighted pentagon when `s_i² = μ_i ≠ 0`. This is the ordered 2-3
move
of the state sum with edge weights `μ`: the new edge `q` carries `μ_q`, which the two factors
`s_q` of the normalisation cancel. -/
theorem normalizedSixj_pentagon {I K : Type*} [Fintype I] [DecidableEq I] [Field K]
    [StarRing K] {N : I → I → I → ℕ}
    {W : ∀ a b c d : I, Matrix (LeftLabel N a b c d) (RightLabel N a b c d) K}
    (hW : IsUnitaryAssociativity N W) (μ s : I → K) (hs : ∀ i, s i ^ 2 = μ i) (hs0 : ∀ i, s i ≠ 0)
    (a b c d p e f g h : I) (X : Fin (N p e d)) (Y : Fin (N e f c)) (Z : Fin (N f a b))
    (C' : Fin (N p a h)) (D' : Fin (N h b g)) (D : Fin (N g c d)) :
    ∑ Cm : Fin (N p f g), normalizedSixj s W f c d p ⟨e, X, Y⟩ ⟨g, Cm, D⟩ *
        normalizedSixj s W a b g p ⟨f, Cm, Z⟩ ⟨h, C', D'⟩ =
      ∑ q : I, μ q * ∑ U : Fin (N e a q), ∑ V : Fin (N q b c), ∑ R : Fin (N h q d),
        normalizedSixj s W a b c e ⟨f, Y, Z⟩ ⟨q, U, V⟩ *
          normalizedSixj s W a q d p ⟨e, X, U⟩ ⟨h, C', R⟩ *
          normalizedSixj s W b c d h ⟨q, R, V⟩ ⟨g, D', D⟩ := by
  have hL : (∑ Cm : Fin (N p f g), normalizedSixj s W f c d p ⟨e, X, Y⟩ ⟨g, Cm, D⟩ *
        normalizedSixj s W a b g p ⟨f, Cm, Z⟩ ⟨h, C', D'⟩) =
      (∑ Cm : Fin (N p f g), W f c d p ⟨e, X, Y⟩ ⟨g, Cm, D⟩ *
          W a b g p ⟨f, Cm, Z⟩ ⟨h, C', D'⟩) /
        (s e * s g * (s f * s h)) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun _ _ => ?_
    simp only [normalizedSixj, Matrix.of_apply]
    rw [div_mul_div_comm]
  rw [hL, hW.2.2, Finset.sum_div]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun U _ => Finset.sum_congr rfl fun V _ =>
    Finset.sum_congr rfl fun R _ => ?_
  simp only [normalizedSixj, Matrix.of_apply]
  rw [← hs q]
  have := hs0 e; have := hs0 f; have := hs0 g; have := hs0 h; have := hs0 q
  field_simp

/-- The 6j data of the trivial subfactor `N = M` (one sector, `N = 1`, `W = 1`,
`d = 1`). -/
def trivialSubfactorData : SubfactorSixjData Unit where
  N := fun _ _ _ => 1
  one := ()
  N_one_left := fun _ _ => rfl
  N_one_right := fun _ _ => rfl
  dual := id
  dual_dual := fun _ => rfl
  N_dual_right := fun _ _ _ => rfl
  N_dual_left := fun _ _ _ => rfl
  W := fun _ _ _ _ => Matrix.of fun _ _ => 1
  isUnitaryAssociativity :=
    ⟨fun _ _ _ _ => by
        ext ⟨⟨⟩, i, i'⟩ ⟨⟨⟩, j, j'⟩
        simp only [Subsingleton.elim i j, Subsingleton.elim i' j', Matrix.mul_apply,
          Matrix.of_apply, Matrix.conjTranspose_apply, star_one, mul_one, Finset.sum_const,
          Finset.card_univ,
          Fintype.card_sigma, Finset.univ_unique, PUnit.default_eq_unit, Fintype.card_prod,
          Fintype.card_unique, Finset.card_singleton, smul_eq_mul, one_smul, Matrix.one_apply,
          ↓reduceIte],
     fun _ _ _ _ => by
        ext ⟨⟨⟩, i, i'⟩ ⟨⟨⟩, j, j'⟩
        simp only [Subsingleton.elim i j, Subsingleton.elim i' j', Matrix.mul_apply,
          Matrix.of_apply, Matrix.conjTranspose_apply, star_one, mul_one, Finset.sum_const,
          Finset.card_univ,
          Fintype.card_sigma, Finset.univ_unique, PUnit.default_eq_unit, Fintype.card_prod,
          Fintype.card_unique, Finset.card_singleton, smul_eq_mul, one_smul, Matrix.one_apply,
          ↓reduceIte],
     by
        intros
        simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Matrix.of_apply,
          mul_one, Finset.sum_const, Finset.card_singleton, one_smul, PUnit.default_eq_unit]⟩
  μ := fun _ => 1
  μ_pos := fun _ => one_pos
  μ_mul := fun _ _ => by
    simp only [mul_one, Finset.univ_unique, PUnit.default_eq_unit, Nat.cast_one,
      Finset.sum_const, Finset.card_singleton, one_smul]

/-- The Turaev–Viro–Ocneanu invariant of the trivial subfactor is `1` on every oriented ordered
triangulation. -/
theorem ocneanuInvariant_trivial {M : Type u} [TopologicalSpace M] (T : OrderedTriangulation M)
    (o : T.Orientation) : ocneanuInvariant trivialSubfactorData T o = 1 := by
  have hW : normalizedSixj (fun i => (Real.sqrt (trivialSubfactorData.μ i) : ℂ))
      trivialSubfactorData.W = fun _ _ _ _ => Matrix.of fun _ _ => 1 := by
    funext a b c d
    ext x y
    simp only [normalizedSixj, trivialSubfactorData, Matrix.of_apply, Real.sqrt_one,
      Complex.ofReal_one, mul_one, ne_eq, one_ne_zero, not_false_eq_true, div_self]
  have hW' : (fun a b c d =>
      (normalizedSixj (fun i => (Real.sqrt (trivialSubfactorData.μ i) : ℂ))
      trivialSubfactorData.W a b c d)ᴴ) = fun _ _ _ _ => Matrix.of fun _ _ => 1 := by
    funext a b c d
    ext x y
    dsimp only [normalizedSixj, Matrix.of_apply, trivialSubfactorData]
    simp only [Real.sqrt_one, Complex.ofReal_one, mul_one, div_one]
    exact star_one ℂ
  rw [ocneanuInvariant, hW', hW]
  change T.stateSum (fun _ _ _ : Unit => 1) o (fun _ _ _ _ => Matrix.of fun _ _ => (1 : ℂ))
    (fun _ _ _ _ => Matrix.of fun _ _ => (1 : ℂ)) (fun _ => ((1 : ℝ) : ℂ)) = 1
  rw [Complex.ofReal_one, stateSum_unit]
  simp only [one_pow, inv_one, ite_self, Finset.prod_const_one, mul_one]

/-- Subfactor 6j data pins the dimensions: with one sector and `N = 1` the statistical dimension
is `1` (`d² = d`, `d > 0`); `μ = 2` or `μ = 0` is not subfactor data. -/
theorem SubfactorSixjData.μ_eq_one_of_unit (D : SubfactorSixjData Unit)
    (hN : D.N () () () = 1) : D.μ () = 1 := by
  have h := D.μ_mul () ()
  have hp := D.μ_pos ()
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, hN, Nat.cast_one,
    one_mul] at h
  nlinarith

/-- There are 6j-data with one sector, those of the trivial subfactor. -/
theorem nonempty_subfactorSixjData_unit : Nonempty (SubfactorSixjData Unit) :=
  ⟨trivialSubfactorData⟩

/-- Non-instance: there is no subfactor 6j data on the empty label set (a subfactor always has
the identity sector). -/
theorem isEmpty_subfactorSixjData_empty : IsEmpty (SubfactorSixjData Empty) :=
  ⟨fun D => D.one.elim⟩

section DW

variable {G : Type*} [Group G] [DecidableEq G]

/-- A face colour of `Vec_G` forces `c = ab`. -/
theorem eq_of_fin_ofGroup {c a b : G} (x : Fin (groupRule G c a b)) : c = a * b := by
  by_contra e
  have := x.2
  simp only [groupRule, DijkgraafWitten.fusionMultiplicity, e, ↓reduceIte, not_lt_zero] at this

/-- Face colours of `Vec_G` are unique. -/
theorem fin_ofGroup_eq {c a b : G} (x y : Fin (groupRule G c a b)) : x = y := Fin.ext (by
  have := x.2; have := y.2; simp only [groupRule, DijkgraafWitten.fusionMultiplicity] at *; split_ifs at * <;> omega)

instance (c a b : G) : Subsingleton (Fin (groupRule G c a b)) := ⟨fin_ofGroup_eq⟩

instance (a b c d : G) : Subsingleton (LeftLabel (groupRule G) a b c d) := ⟨by
  rintro ⟨n, A, B⟩ ⟨n', A', B'⟩
  obtain rfl := eq_of_fin_ofGroup B; obtain rfl := eq_of_fin_ofGroup B'
  rw [fin_ofGroup_eq A A', fin_ofGroup_eq B B']⟩

instance (a b c d : G) : Subsingleton (RightLabel (groupRule G) a b c d) := ⟨by
  rintro ⟨m, C, D⟩ ⟨m', C', D'⟩
  obtain rfl := eq_of_fin_ofGroup D; obtain rfl := eq_of_fin_ofGroup D'
  rw [fin_ofGroup_eq C C', fin_ofGroup_eq D D']⟩

/-- The Dijkgraaf–Witten matrices of a function `α` of three group elements, over the
fusion rule of the group. A left and a right label exist only on a flat colouring and are then
unique, so the matrix of `(a, b, c, d)` has at most one entry, which is `α(a, b, c)`. -/
def groupSixj {K : Type} (α : G → G → G → K) (a b c d : G) :
    Matrix (LeftLabel (groupRule G) a b c d) (RightLabel (groupRule G) a b c d) K :=
  Matrix.of fun _ _ => α a b c

/-- The Dijkgraaf–Witten symbols of a unitary 3-cocycle form a set of 6j-symbols. -/
theorem isUnitaryAssociativity_groupSixj [Fintype G] {K : Type} [CommRing K] [StarRing K]
    (α : G → G → G → K)
    (hα : ∀ a b c d, α b c d * α a (b * c) d * α a b c = α (a * b) c d * α a b (c * d))
    (hu : ∀ a b c, star (α a b c) * α a b c = 1) :
    IsUnitaryAssociativity (groupRule G) (groupSixj α) := by
  refine ⟨fun a b c d => ?_, fun a b c d => ?_, ?_⟩
  · ext x y
    obtain rfl := Subsingleton.elim x y
    obtain ⟨n, A, B⟩ := x
    obtain rfl := eq_of_fin_ofGroup B
    obtain rfl := eq_of_fin_ofGroup A
    rw [Matrix.one_apply_eq, Matrix.mul_apply, Fintype.sum_subsingleton _
      (⟨b * c, ⟨0, by simp only [groupRule, DijkgraafWitten.fusionMultiplicity, mul_assoc, ↓reduceIte, Order.lt_one_iff]⟩,
          ⟨0, by simp only [groupRule, DijkgraafWitten.fusionMultiplicity, ↓reduceIte, Order.lt_one_iff]⟩⟩ :
        RightLabel (groupRule G) a b c (a * b * c))]
    simp only [groupSixj, Matrix.of_apply, Matrix.conjTranspose_apply, mul_comm _ (star _), hu]
  · ext x y
    obtain rfl := Subsingleton.elim x y
    obtain ⟨m, C, D⟩ := x
    obtain rfl := eq_of_fin_ofGroup D
    obtain rfl := eq_of_fin_ofGroup C
    rw [Matrix.one_apply_eq, Matrix.mul_apply, Fintype.sum_subsingleton _
      (⟨a * b, ⟨0, by simp only [groupRule, DijkgraafWitten.fusionMultiplicity, mul_assoc, ↓reduceIte, Order.lt_one_iff]⟩,
          ⟨0, by simp only [groupRule, DijkgraafWitten.fusionMultiplicity, ↓reduceIte, Order.lt_one_iff]⟩⟩ :
        LeftLabel (groupRule G) a b c (a * (b * c)))]
    simp only [groupSixj, Matrix.conjTranspose_apply, Matrix.of_apply, hu]
  · intro a b c d p e f g h X Y Z C' D' D
    obtain rfl := eq_of_fin_ofGroup Z
    obtain rfl := eq_of_fin_ofGroup Y
    obtain rfl := eq_of_fin_ofGroup X
    obtain rfl := eq_of_fin_ofGroup D
    obtain rfl := eq_of_fin_ofGroup D'
    rw [Fintype.sum_subsingleton _
        (⟨0, by simp only [groupRule, DijkgraafWitten.fusionMultiplicity, mul_assoc, ↓reduceIte, Order.lt_one_iff]⟩ :
          Fin (groupRule G (a * b * c * d) (a * b) (c * d))),
      Fintype.sum_eq_single (b * c),
      Fintype.sum_subsingleton _
        (⟨0, by simp only [groupRule, DijkgraafWitten.fusionMultiplicity, mul_assoc, ↓reduceIte, Order.lt_one_iff]⟩ :
          Fin (groupRule G (a * b * c) a (b * c))),
      Fintype.sum_subsingleton _
        (⟨0, by simp only [groupRule, DijkgraafWitten.fusionMultiplicity, ↓reduceIte, Order.lt_one_iff]⟩ :
          Fin (groupRule G (b * c) b c)),
      Fintype.sum_subsingleton _
        (⟨0, by simp only [groupRule, DijkgraafWitten.fusionMultiplicity, mul_assoc, ↓reduceIte, Order.lt_one_iff]⟩ :
          Fin (groupRule G (b * (c * d)) (b * c) d))]
    · simp only [groupSixj, mul_assoc, Matrix.of_apply]
      linear_combination (hα a b c d).symm
    · intro q hq
      have : IsEmpty (Fin (groupRule G (a * b * c) a q)) :=
        ⟨fun x => hq (mul_left_cancel ((eq_of_fin_ofGroup x).symm.trans (mul_assoc a b c)))⟩
      simp only [Finset.univ_eq_empty, Finset.sum_empty]

end DW

/-- The group `ℤ/2`, written multiplicatively. -/
abbrev Z2 : Type := Multiplicative (ZMod 2)

/-- The subfactor 6j data of the group subfactor `R ⊂ R ⋊ ℤ/2` (the fusion category
`Vec_{ℤ/2}`, trivial 3-cocycle): sectors `ℤ/2` with unit `1` and `ā = a⁻¹`, `N^c_{a,b} = [c
= ab]`,
all 6j-symbols `1`, all statistical dimensions `1` (`1 · 1 = Σ_c [c = ab]`). -/
def groupZ2SubfactorData : SubfactorSixjData Z2 where
  N := groupRule Z2
  one := 1
  N_one_left := by decide
  N_one_right := by decide
  dual := fun a => a⁻¹
  dual_dual := inv_inv
  N_dual_right := by decide
  N_dual_left := by decide
  W := groupSixj fun _ _ _ => (1 : ℂ)
  isUnitaryAssociativity :=
    isUnitaryAssociativity_groupSixj _ (fun _ _ _ _ => by simp only [mul_one])
      fun _ _ _ => by simp only [star_one, mul_one]
  μ := fun _ => 1
  μ_pos := fun _ => one_pos
  μ_mul := fun a b => by
    simp only [mul_one, groupRule, DijkgraafWitten.fusionMultiplicity, Nat.cast_ite, Nat.cast_one, CharP.cast_eq_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Every nonempty set of at most four vertices of `∂Δ⁴` spans a face. -/
theorem map_vertex_mem_faces {t : Finset (Fin boundaryFourSimplex.card)} (ht : t.Nonempty)
    (ht5 : t.card < 5) : t.map boundaryFourSimplex.vertex ∈ boundaryFourSimplex.complex.faces := by
  change (t.map _).Nonempty ∧ t.map _ ⊆ allVtx ∧ t.map _ ≠ allVtx
  refine ⟨ht.map, fun x hx => ?_, fun h => ?_⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hx
    convert Finset.mem_map_of_mem vtx (Finset.mem_univ (Fin.cast boundaryFourSimplex_card i))
      using 1
    exact boundaryFourSimplex_vertex i
  · have h1 := congrArg Finset.card h
    have h3 : allVtx.card = 5 := by
      simp only [allVtx, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have h2 : t.card = 5 :=
      (Finset.card_map (s := t) boundaryFourSimplex.vertex).symm.trans (h1.trans h3)
    omega

/-- The edges of `∂Δ⁴` are the pairs `i < j` of `{0, …, 4}`. -/
def edgeEquiv : boundaryFourSimplex.Simplex 1 ≃ {p : Fin 5 × Fin 5 // p.1 < p.2} where
  toFun σ := ⟨(Fin.cast boundaryFourSimplex_card (σ.1 0),
    Fin.cast boundaryFourSimplex_card (σ.1 1)), σ.2.1 (show (0 : Fin 2) < 1 by decide)⟩
  invFun p := ⟨![Fin.cast boundaryFourSimplex_card.symm p.1.1,
      Fin.cast boundaryFourSimplex_card.symm p.1.2],
    Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i; exact p.2,
    map_vertex_mem_faces (Finset.univ_nonempty.image _)
      (Finset.card_image_le.trans_lt (by rw [Finset.card_univ, Fintype.card_fin]; omega))⟩
  left_inv σ := Subtype.ext (funext fun i => by fin_cases i <;> rfl)
  right_inv _ := rfl

/-- The triangles of `∂Δ⁴` are the triples `i < j < k` of `{0, …, 4}`. -/
def triangleEquiv :
    boundaryFourSimplex.Simplex 2 ≃ {s : Fin 3 → Fin 5 // ∀ a b, a < b → s a < s b} where
  toFun σ := ⟨Fin.cast boundaryFourSimplex_card ∘ σ.1, fun _ _ h => σ.2.1 h⟩
  invFun s := ⟨Fin.cast boundaryFourSimplex_card.symm ∘ s.1, fun a b h => s.2 a b h,
    map_vertex_mem_faces (Finset.univ_nonempty.image _)
      (Finset.card_image_le.trans_lt (by rw [Finset.card_univ, Fintype.card_fin]; omega))⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A `ℤ/2`-colouring of the vertex pairs `i < j` of `{0, …, 4}` is flat when
`λ(xz) = λ(xy) λ(yz)` for every `x < y < z`. -/
def IsFlatColouring (ℓ : {p : Fin 5 × Fin 5 // p.1 < p.2} → Z2) : Prop :=
  ∀ t : {s : Fin 3 → Fin 5 // ∀ a b, a < b → s a < s b},
    ℓ ⟨(t.1 0, t.1 2), t.2 0 2 (by decide)⟩ =
      ℓ ⟨(t.1 0, t.1 1), t.2 0 1 (by decide)⟩ * ℓ ⟨(t.1 1, t.1 2), t.2 1 2 (by decide)⟩

/-- Flatness is decidable (finitely many triangles). -/
instance : DecidablePred IsFlatColouring := fun _ => by
  unfold IsFlatColouring
  infer_instance

/-- Flatness at the triangle `x < y < z`. -/
theorem IsFlatColouring.apply {ℓ : {p : Fin 5 × Fin 5 // p.1 < p.2} → Z2}
    (h : IsFlatColouring ℓ) {x y z : Fin 5} (hxy : x < y) (hyz : y < z) :
    ℓ ⟨(x, z), hxy.trans hyz⟩ = ℓ ⟨(x, y), hxy⟩ * ℓ ⟨(y, z), hyz⟩ :=
  h ⟨![x, y, z], fun _ _ hab => (Fin.strictMono_iff_lt_succ.2 fun i => by
    fin_cases i
    exacts [hxy, hyz]) hab⟩

/-- The product of the face multiplicities of `Vec_{ℤ/2}` over the triangles is the
indicator of flatness. -/
theorem prod_ofGroup_eq_ite (ℓ : {p : Fin 5 × Fin 5 // p.1 < p.2} → Z2) :
    ∏ t : {s : Fin 3 → Fin 5 // ∀ a b, a < b → s a < s b},
      groupRule Z2 (ℓ ⟨(t.1 0, t.1 2), t.2 0 2 (by decide)⟩)
        (ℓ ⟨(t.1 0, t.1 1), t.2 0 1 (by decide)⟩) (ℓ ⟨(t.1 1, t.1 2), t.2 1 2 (by decide)⟩) =
      if IsFlatColouring ℓ then 1 else 0 := by
  simp only [groupRule, DijkgraafWitten.fusionMultiplicity]
  rw [Fintype.prod_boole]
  rfl

/-- A flat colouring is determined by its values `λ(0, j)`, through
`λ(i, j) = λ(0, i)⁻¹ λ(0, j)`, and every choice of them is flat. -/
def flatColouringEquiv : {ℓ // IsFlatColouring ℓ} ≃ (Fin 4 → Z2) where
  toFun ℓ j := ℓ.1 ⟨(0, j.succ), Fin.succ_pos j⟩
  invFun f := ⟨fun p =>
      ((Fin.cons 1 f : Fin 5 → Z2) p.1.1)⁻¹ * (Fin.cons 1 f : Fin 5 → Z2) p.1.2,
    fun _ => by simp only [mul_assoc, mul_inv_cancel_left]⟩
  left_inv ℓ := by
    refine Subtype.ext (funext fun ⟨⟨i, j⟩, hij⟩ => ?_)
    induction j using Fin.cases with
    | zero => exact absurd hij (Fin.not_lt_zero _)
    | succ j =>
      induction i using Fin.cases with
      | zero => simp only [Fin.cons_zero, Fin.cons_succ, inv_one, one_mul]
      | succ i =>
        simp only [Fin.cons_succ]
        rw [ℓ.2.apply (Fin.succ_pos i) hij, inv_mul_cancel_left]
  right_inv f := funext fun j => by simp only [Fin.cons_zero, Fin.cons_succ, inv_one, one_mul]

/-- The flat `ℤ/2`-colourings of the ten vertex pairs of `{0, …, 4}`
(`λ(xz) = λ(xy) λ(yz)` for every `x < y < z`) are the `2⁵ / 2 = 16` coboundaries: the product
over triangles is the indicator of flatness, and `flatColouringEquiv` counts `2⁴` of them. -/
theorem sum_prod_ofGroup_flat :
    ∑ ℓ : {p : Fin 5 × Fin 5 // p.1 < p.2} → Z2,
      ∏ t : {s : Fin 3 → Fin 5 // ∀ a b, a < b → s a < s b},
        groupRule Z2 (ℓ ⟨(t.1 0, t.1 2), t.2 0 2 (by decide)⟩)
          (ℓ ⟨(t.1 0, t.1 1), t.2 0 1 (by decide)⟩) (ℓ ⟨(t.1 1, t.1 2), t.2 1 2 (by decide)⟩) =
      16 := by
  simp only [prod_ofGroup_eq_ite, Finset.sum_boole, Nat.cast_id, ← Fintype.card_subtype,
    Fintype.card_congr flatColouringEquiv, Fintype.card_pi, Fintype.card_multiplicative,
    ZMod.card, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rfl

/-- `∂Δ⁴` has `16` flat `ℤ/2`-colourings (face multiplicities all `1`). -/
theorem boundaryFourSimplex_sum_prod_mult :
    ∑ ℓ : boundaryFourSimplex.Simplex 1 → Z2, ∏ t : boundaryFourSimplex.Simplex 2,
      boundaryFourSimplex.mult (groupRule Z2) ℓ t = 16 := by
  rw [← sum_prod_ofGroup_flat]
  exact Fintype.sum_equiv (edgeEquiv.arrowCongr (Equiv.refl Z2)) _ _ fun ℓ =>
    Fintype.prod_equiv triangleEquiv _ _ fun _ => rfl

/-- Test (`Z(S³) = w⁻¹`, `w = Σ_i d_i²`) at the group subfactor `R ⊂ R ⋊ ℤ/2`: on `∂Δ⁴` with
its boundary orientation every tetrahedron weighs `1`, the `16` flat colourings of the `10`
edges contribute `1` each and the others `0`, and `w⁻⁵ = 2⁻⁵`, so `Z = 16 / 32 = 1 / 2`. -/
theorem ocneanuInvariant_groupZ2_boundaryFourSimplex :
    ocneanuInvariant groupZ2SubfactorData boundaryFourSimplex boundaryFourSimplexOrientation =
      1 / 2 := by
  have hW : ∀ a b c d x y, normalizedSixj (fun i => (Real.sqrt (groupZ2SubfactorData.μ i) : ℂ))
      groupZ2SubfactorData.W a b c d x y = 1 := fun a b c d x y => by
    simp only [normalizedSixj, Matrix.of_apply, groupZ2SubfactorData, groupSixj,
      Real.sqrt_one, Complex.ofReal_one, mul_one, div_one]
    rfl
  have hN : groupZ2SubfactorData.N = groupRule Z2 := rfl
  have hμ : ∀ i, ((groupZ2SubfactorData.μ i : ℝ) : ℂ) = 1 := fun _ => Complex.ofReal_one
  rw [ocneanuInvariant, OrderedTriangulation.stateSum]
  simp only [hμ, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_multiplicative,
    ZMod.card, nsmul_eq_mul, Nat.cast_ofNat, mul_one, Finset.prod_const_one, Fin.isValue, hW,
    Matrix.conjTranspose_apply, star_one, ite_self, Fintype.card_pi, Fintype.card_fin,
    Nat.cast_prod, one_mul, one_div]
  rw [hN, ← Nat.cast_ofNat (R := ℂ) (n := 2)]
  simp only [← Nat.cast_prod, ← Nat.cast_sum, ← Nat.cast_pow, boundaryFourSimplex_sum_prod_mult,
    boundaryFourSimplex_card]
  norm_num

/-- The Fibonacci subfactor 6j data (the even part of the `A₄` subfactor, index `φ²`): sectors
`1 = false`, `τ = true`, both self-conjugate, `d_1 = 1`, `d_τ = φ`, and
`F^{τττ}_τ = [[φ⁻¹, φ^{-1/2}], [φ^{-1/2}, -φ⁻¹]]`. -/
def fibonacciSubfactorData : SubfactorSixjData Bool where
  N := fibN
  one := false
  N_one_left := by decide
  N_one_right := by decide
  dual := id
  dual_dual := fun _ => rfl
  N_dual_right := by decide
  N_dual_left := by decide
  W := fibSixj ((Real.goldenRatio⁻¹ : ℝ) : ℂ) ((Real.sqrt Real.goldenRatio⁻¹ : ℝ) : ℂ)
  isUnitaryAssociativity := fibSixj_isUnitaryAssociativity _ _
    (by exact_mod_cast inv_goldenRatio_mul_add)
    (by exact_mod_cast Real.mul_self_sqrt (inv_nonneg.2 Real.goldenRatio_pos.le))
    (Complex.conj_ofReal _) (Complex.conj_ofReal _)
  μ := fun b => if b then Real.goldenRatio else 1
  μ_pos := fun b => by cases b; exacts [one_pos, Real.goldenRatio_pos]
  μ_mul := fun a b => by
    cases a <;> cases b <;>
      simp only [fibN, Real.goldenRatio_sq, ← sq, add_comm, Bool.false_eq_true, ↓reduceIte,
        one_pow, Fintype.univ_bool, mul_ite, mul_one, Finset.mem_singleton, Bool.true_eq_false,
        not_false_eq_true, Finset.sum_insert, CharP.cast_eq_zero, zero_mul, Finset.sum_singleton,
        Nat.cast_one, zero_add, one_mul]

/-- The Fibonacci data has a sector of statistical dimension `≠ 1`. -/
theorem fibonacciSubfactorData_μ_true : fibonacciSubfactorData.μ true = Real.goldenRatio := rfl

/-- Non-instance: the raw Fibonacci 6j-symbols (which satisfy the unweighted pentagon) fail the
`μ`-weighted pentagon at the outer sectors all `τ`: `φ⁻² ≠ φ^{-1/2} φ^{-1/2} + φ ·
(-φ⁻¹)³`.
So the state sum with edge weights `μ` of the raw symbols is not invariant under the ordered
2-3 move; `ocneanuInvariant` uses `normalizedSixj`, which satisfies it
(`normalizedSixj_pentagon`). -/
theorem fibonacci_raw_not_weighted_pentagon (x : Fin (fibN true true true)) :
    ∑ Cm : Fin (fibN true true true),
        fibonacciSubfactorData.W true true true true ⟨true, x, x⟩ ⟨true, Cm, x⟩ *
          fibonacciSubfactorData.W true true true true ⟨true, Cm, x⟩ ⟨true, x, x⟩ ≠
      ∑ q : Bool, (fibonacciSubfactorData.μ q : ℂ) * ∑ U : Fin (fibN true true q),
        ∑ V : Fin (fibN q true true), ∑ R : Fin (fibN true q true),
          fibonacciSubfactorData.W true true true true ⟨true, x, x⟩ ⟨q, U, V⟩ *
            fibonacciSubfactorData.W true q true true ⟨true, x, U⟩ ⟨true, x, R⟩ *
            fibonacciSubfactorData.W true true true true ⟨q, R, V⟩ ⟨true, x, x⟩ := by
  have hv := Real.mul_self_sqrt (inv_nonneg.2 Real.goldenRatio_pos.le)
  have hP := Real.goldenRatio_ne_zero
  have hP2 := Real.goldenRatio_sq
  dsimp only [fibonacciSubfactorData, fibSixj, Matrix.of_apply]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Fintype.sum_bool]
  simp only [fibN, fibEntry, Bool.and_true, Bool.and_false, Nat.cast_one, one_mul,
    mul_one, ↓reduceIte, Bool.false_eq_true]
  generalize Real.sqrt Real.goldenRatio⁻¹ = w at *
  generalize Real.goldenRatio = P at *
  intro h
  push_cast at h
  have hE : ((P⁻¹ * P⁻¹ : ℝ) : ℂ) = ((w * w + P * (-P⁻¹) ^ 3 : ℝ) : ℂ) := by
    push_cast
    linear_combination h
  have hE' := Complex.ofReal_injective hE
  rw [hv] at hE'
  have hPinv : P * P⁻¹ = 1 := mul_inv_cancel₀ hP
  have e : P = 2 := by
    linear_combination (-P ^ 2) * hE' + ((P * P⁻¹) ^ 2 + 2 * (P * P⁻¹) + 2 - P) * hPinv
  rw [e] at hP2
  norm_num at hP2

/-- Characterisation in its easiest instance: one colour, `N = 1`, the constant symbol `z` on the
tetrahedra of sign `1` and `z'` on those of sign `-1`, `μ = m` with `w = m² ≠ 0`. The state sum of
any ordered triangulation is `(m²)^{-v} · m^{#edges} · Π_σ (z if σ has sign 1, z' otherwise)`. -/
theorem stateSumOfSymbols_unit {K : Type*} [Field K] {M : Type u} [TopologicalSpace M]
    (T : OrderedTriangulation M) (o : T.Orientation) (m z z' : K)
    (hw : ∑ _i : Unit, m ^ 2 ≠ 0) :
    T.stateSumOfSymbols (fun _ _ _ : Unit => 1) o (fun _ _ _ _ => Matrix.of fun _ _ => z)
        (fun _ _ _ _ => Matrix.of fun _ _ => z') (fun _ => m) hw =
      ((m ^ 2) ^ T.card)⁻¹ * (m ^ Fintype.card (T.Simplex 1) *
        ∏ σ : T.Simplex 3, if o.sign σ = 1 then z else z') :=
  stateSum_unit T o m z z'

/-- The unsigned sum (48) of the source, which has one weight for each tetrahedron: with the same
family `W` on both signs the state sum is `w⁻ᵛ ∑_λ (∏_E μ) ∑_φ ∏_σ W(σ; λ, φ)` whatever the signs,
where a tetrahedron `σ = 0123` with edge colouring `ℓ` and face labels `φ` weighs the entry of `W`
at the colours of the edges `01, 12, 23, 03`, the left label `(ℓ 02, φ 023, φ 012)` and the right
label `(ℓ 13, φ 013, φ 123)`. -/
theorem stateSumOfSymbols_self_eq_sum {M : Type u} [TopologicalSpace M]
    (T : OrderedTriangulation M) {I K : Type*} [Fintype I] [Field K] (N : I → I → I → ℕ)
    (o : T.Orientation)
    (W : ∀ a b c d : I, Matrix (LeftLabel N a b c d) (RightLabel N a b c d) K)
    (μ : I → K) (hw : ∑ i, μ i ^ 2 ≠ 0) :
    T.stateSumOfSymbols N o W W μ hw =
      ((∑ i, μ i ^ 2) ^ T.card)⁻¹ * ∑ ℓ : T.Simplex 1 → I, (∏ e, μ (ℓ e)) *
        ∑ φ : ∀ t, Fin (T.mult N ℓ t), ∏ σ : T.Simplex 3,
          W (ℓ (σ.edge 0 1 (by decide))) (ℓ (σ.edge 1 2 (by decide)))
            (ℓ (σ.edge 2 3 (by decide))) (ℓ (σ.edge 0 3 (by decide)))
            ⟨ℓ (σ.edge 0 2 (by decide)), φ (σ.triangle 0 2 3 (by decide) (by decide)),
              φ (σ.triangle 0 1 2 (by decide) (by decide))⟩
            ⟨ℓ (σ.edge 1 3 (by decide)), φ (σ.triangle 0 1 3 (by decide) (by decide)),
              φ (σ.triangle 1 2 3 (by decide) (by decide))⟩ := by
  simp only [OrderedTriangulation.stateSumOfSymbols, OrderedTriangulation.stateSum,
    Matrix.transpose_apply, ite_self]

/-- Degenerate case: the state sum of the empty 3-manifold is `1`, for any data with `w ≠ 0`
(`v = 0`, one empty colouring, empty products). -/
theorem stateSumOfSymbols_empty {I K : Type*} [Fintype I] [Field K] (N : I → I → I → ℕ)
    (Wpos Wneg : ∀ a b c d : I, Matrix (LeftLabel N a b c d) (RightLabel N a b c d) K)
    (μ : I → K) (hw : ∑ i, μ i ^ 2 ≠ 0) :
    emptyTriangulation.{u}.stateSumOfSymbols N emptyOrientation Wpos Wneg μ hw = 1 :=
  stateSum_empty N _ _ μ

/-- Reversing the orientation (every sign negated) exchanges the two families of symbols. -/
theorem stateSumOfSymbols_neg_orientation {M : Type u} [TopologicalSpace M]
    (T : OrderedTriangulation M) {I K : Type*} [Fintype I] [Field K] (N : I → I → I → ℕ)
    (o o' : T.Orientation) (h : ∀ σ, o'.sign σ = -o.sign σ)
    (Wpos Wneg : ∀ a b c d : I, Matrix (LeftLabel N a b c d) (RightLabel N a b c d) K)
    (μ : I → K) (hw : ∑ i, μ i ^ 2 ≠ 0) :
    T.stateSumOfSymbols N o' Wpos Wneg μ hw = T.stateSumOfSymbols N o Wneg Wpos μ hw := by
  have hne : ¬ (-1 : ℤˣ) = 1 := by decide
  simp only [OrderedTriangulation.stateSumOfSymbols, OrderedTriangulation.stateSum,
    Matrix.transpose_apply]
  refine congrArg _ (Finset.sum_congr rfl fun ℓ _ => congrArg _ (Finset.sum_congr rfl fun φ _ =>
    Finset.prod_congr rfl fun σ _ => ?_))
  rcases Int.units_eq_one_or (o.sign σ) with h1 | h1 <;>
    simp only [h σ, h1, hne, neg_neg, if_true, if_false]

/-- The normalised Ocneanu data is the state sum of the normalised 6j-symbols `W / (s s)`,
`s_i = √d_i`, on the tetrahedra of sign `1` and of their complex conjugates on those of sign
`-1`, with `μ_i = d_i`. -/
theorem ocneanuInvariant_eq_stateSumOfSymbols {I : Type*} [Fintype I] [DecidableEq I]
    (D : SubfactorSixjData I) {M : Type u} [TopologicalSpace M] (T : OrderedTriangulation M)
    (o : T.Orientation) (hw : ∑ i, (D.μ i : ℂ) ^ 2 ≠ 0) :
    ocneanuInvariant D T o = T.stateSumOfSymbols D.N o
      (normalizedSixj (fun i => (Real.sqrt (D.μ i) : ℂ)) D.W)
      (fun a b c d => (normalizedSixj (fun i => (Real.sqrt (D.μ i) : ℂ)) D.W a b c d).map star)
      (fun i => (D.μ i : ℂ)) hw :=
  rfl

/-- Test (`Z(S³) = 1 / |G|` for Dijkgraaf–Witten data): the group `ℤ/2` with the trivial
cocycle, so that both families are `1` on the flat colourings, and `μ = 1`, on `∂Δ⁴` with its
boundary orientation. Here `w = 2`, the `16` flat colourings of the `10` edges contribute `1`
each, and `Z = 2⁻⁵ · 16 = 1 / 2`. -/
theorem stateSumOfSymbols_dijkgraafWitten_boundaryFourSimplex :
    boundaryFourSimplex.stateSumOfSymbols (groupRule Z2) boundaryFourSimplexOrientation
        (groupSixj fun _ _ _ => (1 : ℚ)) (groupSixj fun _ _ _ => (1 : ℚ))
        (fun _ => 1) (by norm_num) = 1 / 2 := by
  rw [OrderedTriangulation.stateSumOfSymbols, OrderedTriangulation.stateSum]
  simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_multiplicative,
    ZMod.card, nsmul_eq_mul, Nat.cast_ofNat, mul_one, Finset.prod_const_one, Fin.isValue,
    groupSixj, Matrix.of_apply, Matrix.transpose_apply, ite_self, Fintype.card_pi,
    Fintype.card_fin, Nat.cast_prod, one_mul, one_div]
  rw [← Nat.cast_ofNat (R := ℚ) (n := 2)]
  simp only [← Nat.cast_prod, ← Nat.cast_sum, ← Nat.cast_pow, boundaryFourSimplex_sum_prod_mult,
    boundaryFourSimplex_card]
  norm_num

/-- The tetrahedra of `∂Δ⁴` are the quadruples `i < j < k < l` of `{0, …, 4}`. -/
def tetrahedronEquiv :
    boundaryFourSimplex.Simplex 3 ≃ {s : Fin 4 → Fin 5 // ∀ a b, a < b → s a < s b} where
  toFun σ := ⟨Fin.cast boundaryFourSimplex_card ∘ σ.1, fun _ _ h => σ.2.1 h⟩
  invFun s := ⟨Fin.cast boundaryFourSimplex_card.symm ∘ s.1, fun a b h => s.2 a b h,
    map_vertex_mem_faces (Finset.univ_nonempty.image _)
      (Finset.card_image_le.trans_lt (by rw [Finset.card_univ, Fintype.card_fin]; omega))⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Three tetrahedra of `∂Δ⁴` (those omitting `e₀`, `e₂`, `e₄`) have vertex sum even. -/
theorem card_tetrahedra_even :
    (Finset.univ.filter fun s : {s : Fin 4 → Fin 5 // ∀ a b, a < b → s a < s b} =>
      (-1 : ℤˣ) ^ (∑ m, (s.1 m : ℕ)) = 1).card = 3 := by
  decide +kernel

/-- Two tetrahedra of `∂Δ⁴` (those omitting `e₁`, `e₃`) have vertex sum odd. -/
theorem card_tetrahedra_odd :
    (Finset.univ.filter fun s : {s : Fin 4 → Fin 5 // ∀ a b, a < b → s a < s b} =>
      ¬ (-1 : ℤˣ) ^ (∑ m, (s.1 m : ℕ)) = 1).card = 2 := by
  decide +kernel

/-- Sign check: on `∂Δ⁴` with its boundary orientation, one colour, constant symbols `z` on
sign `1` and `z'` on sign `-1`, `μ = 1`, the state sum is `z³ z'²`: three tetrahedra have sign
`1` (those omitting `e₀`, `e₂`, `e₄`), two have sign `-1`. -/
theorem stateSumOfSymbols_boundaryFourSimplex_sign (z z' : ℚ) :
    boundaryFourSimplex.stateSumOfSymbols (fun _ _ _ : Unit => 1) boundaryFourSimplexOrientation
        (fun _ _ _ _ => Matrix.of fun _ _ => z) (fun _ _ _ _ => Matrix.of fun _ _ => z')
        (fun _ => 1) (by norm_num) = z ^ 3 * z' ^ 2 := by
  rw [stateSumOfSymbols_unit,
    ← Fintype.prod_equiv tetrahedronEquiv.symm (fun s => if boundaryFourSimplexOrientation.sign
      (tetrahedronEquiv.symm s) = 1 then z else z') _ fun _ => rfl]
  have key : ∀ s : {s : Fin 4 → Fin 5 // ∀ a b, a < b → s a < s b},
      boundaryFourSimplexOrientation.sign (tetrahedronEquiv.symm s) =
        (-1) ^ (∑ m, (s.1 m : ℕ)) := fun _ => rfl
  simp only [key]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, card_tetrahedra_even,
    card_tetrahedra_odd]
  simp only [one_pow, inv_one, one_mul]

/-- The second family is used: on `∂Δ⁴` the signed state sum with `z = 1`, `z' = 2` is `4`,
not the value `1` of the unsigned sum with the one symbol `z = 1` on every tetrahedron. -/
theorem stateSumOfSymbols_boundaryFourSimplex_ne_unsigned :
    boundaryFourSimplex.stateSumOfSymbols (fun _ _ _ : Unit => 1) boundaryFourSimplexOrientation
        (fun _ _ _ _ => Matrix.of fun _ _ => (1 : ℚ)) (fun _ _ _ _ => Matrix.of fun _ _ => 2)
        (fun _ => 1) (by norm_num) ≠
      boundaryFourSimplex.stateSumOfSymbols (fun _ _ _ : Unit => 1)
        boundaryFourSimplexOrientation (fun _ _ _ _ => Matrix.of fun _ _ => (1 : ℚ))
        (fun _ _ _ _ => Matrix.of fun _ _ => 1) (fun _ => 1) (by norm_num) := by
  rw [stateSumOfSymbols_boundaryFourSimplex_sign, stateSumOfSymbols_boundaryFourSimplex_sign]
  norm_num

/-- The labels of the symbols against the page: a family at `(a, b, c, d) = (i, j, k, l)` has
left labels `(n, A ∈ H^l_{n,k}, B ∈ H^n_{i,j})` and right labels `(m, C ∈ H^l_{i,m},
D ∈ H^m_{j,k})`, the labels of `W(σ; λ, φ)` in (48). -/
theorem leftLabel_rightLabel_dictionary {I : Type*} (N : I → I → I → ℕ) (i j k l : I) :
    LeftLabel N i j k l = (Σ n : I, Fin (N l n k) × Fin (N n i j)) ∧
      RightLabel N i j k l = (Σ m : I, Fin (N l i m) × Fin (N m j k)) := ⟨rfl, rfl⟩

/-! ### The combinatorics of an ordered triangulation, stated on the notions by name -/

/-- The `i`-th vertex of an ordered triangulation is a vertex of its complex. -/
theorem vertex_mem_vertices {M : Type u} [TopologicalSpace M] (T : OrderedTriangulation M)
    (i : Fin T.card) : OrderedTriangulation.vertex T i ∈ T.complex.vertices :=
  let _ : LinearOrder T.complex.vertices := T.vertexOrder
  ((monoEquivOfFin T.complex.vertices rfl) i).2

/-- The vertices are listed in increasing order: the `i`-th comes before the `j`-th in the order
of the triangulation exactly when `i < j`. -/
theorem vertex_lt_vertex_iff {M : Type u} [TopologicalSpace M] (T : OrderedTriangulation M)
    (i j : Fin T.card) (hi : OrderedTriangulation.vertex T i ∈ T.complex.vertices)
    (hj : OrderedTriangulation.vertex T j ∈ T.complex.vertices) :
    T.vertexOrder.lt ⟨OrderedTriangulation.vertex T i, hi⟩
      ⟨OrderedTriangulation.vertex T j, hj⟩ ↔ i < j :=
  let _ : LinearOrder T.complex.vertices := T.vertexOrder
  (monoEquivOfFin T.complex.vertices rfl).lt_iff_lt

/-- Every vertex of the complex is listed: the `T.card` vertices are all of them. -/
theorem range_vertex {M : Type u} [TopologicalSpace M] (T : OrderedTriangulation M) :
    Set.range (OrderedTriangulation.vertex T) = T.complex.vertices := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact vertex_mem_vertices T i
  · intro hx
    let _ : LinearOrder T.complex.vertices := T.vertexOrder
    exact ⟨(monoEquivOfFin T.complex.vertices rfl).symm ⟨x, hx⟩,
      congrArg Subtype.val ((monoEquivOfFin T.complex.vertices rfl).apply_symm_apply ⟨x, hx⟩)⟩

/-- The number of vertices is positive exactly when the complex has a vertex. -/
theorem card_pos_iff {M : Type u} [TopologicalSpace M] (T : OrderedTriangulation M) :
    0 < OrderedTriangulation.card T ↔ T.complex.vertices.Nonempty := by
  rw [OrderedTriangulation.card, Fintype.card_pos_iff, Set.nonempty_coe_sort]

/-- A `k`-simplex has `k + 1` distinct vertices: a triangulation with at most `k` vertices has no
`k`-simplex. -/
theorem isEmpty_simplex_of_card_le {M : Type u} [TopologicalSpace M] (T : OrderedTriangulation M)
    (k : ℕ) (h : T.card ≤ k) : IsEmpty (OrderedTriangulation.Simplex T k) :=
  ⟨fun σ => by
    have := Fintype.card_le_of_injective σ.1 σ.2.1.injective
    rw [Fintype.card_fin, Fintype.card_fin] at this
    omega⟩

/-- A `k`-simplex spans a face with `k + 1` vertices: a complex without such a face has no
`k`-simplex, however many vertices it has. -/
theorem isEmpty_simplex_of_forall_card_ne {M : Type u} [TopologicalSpace M]
    (T : OrderedTriangulation M) (k : ℕ) (h : ∀ s ∈ T.complex.faces, s.card ≠ k + 1) :
    IsEmpty (OrderedTriangulation.Simplex T k) :=
  ⟨fun σ => h _ σ.2.2 (by
    rw [Finset.card_map, Finset.card_image_of_injective _ σ.2.1.injective, Finset.card_univ,
      Fintype.card_fin])⟩

/-- The `0`-simplices are the vertices. -/
theorem nat_card_simplex_zero {M : Type u} [TopologicalSpace M] (T : OrderedTriangulation M) :
    Nat.card (OrderedTriangulation.Simplex T 0) = T.card := by
  have e : OrderedTriangulation.Simplex T 0 ≃ Fin T.card :=
    { toFun := fun σ => σ.1 0
      invFun := fun i => ⟨fun _ => i, fun a b hab => absurd hab (by
          rw [Fin.lt_def]
          omega), by
        have : (Finset.univ.image fun _ : Fin (0 + 1) => i) = {i} := by
          ext x
          simp only [Finset.mem_image, Finset.mem_univ, true_and, exists_const,
            Finset.mem_singleton, eq_comm]
        rw [this, Finset.map_singleton]
        exact T.complex.mem_vertices.1 (vertex_mem_vertices T i)⟩
      left_inv := fun σ => Subtype.ext (funext fun a => congrArg σ.1 (Fin.ext (by omega)))
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- `∂Δ⁴` has five vertices, ten edges, ten triangles and five tetrahedra. -/
theorem nat_card_simplex_boundaryFourSimplex :
    Nat.card (OrderedTriangulation.Simplex boundaryFourSimplex 0) = 5 ∧
      Nat.card (OrderedTriangulation.Simplex boundaryFourSimplex 1) = 10 ∧
      Nat.card (OrderedTriangulation.Simplex boundaryFourSimplex 2) = 10 ∧
      Nat.card (OrderedTriangulation.Simplex boundaryFourSimplex 3) = 5 := by
  refine ⟨(nat_card_simplex_zero _).trans boundaryFourSimplex_card, ?_, ?_, ?_⟩
  · rw [Nat.card_congr edgeEquiv, Nat.card_eq_fintype_card]
    decide +kernel
  · rw [Nat.card_congr triangleEquiv, Nat.card_eq_fintype_card]
    decide +kernel
  · rw [Nat.card_congr tetrahedronEquiv, Nat.card_eq_fintype_card]
    decide +kernel

/-- Something that is not a simplex: the five vertices of `∂Δ⁴`, in increasing order, span no
face, the `4`-simplex itself not being part of its boundary. -/
theorem isEmpty_simplex_boundaryFourSimplex_four :
    IsEmpty (OrderedTriangulation.Simplex boundaryFourSimplex 4) :=
  isEmpty_simplex_of_forall_card_ne _ 4 fun s hs h => by
    have hs' : (s : Finset (EuclideanSpace ℝ (Fin 5))).Nonempty ∧ s ⊆ allVtx ∧ s ≠ allVtx := hs
    have hc : allVtx.card = 5 := by
      simp only [allVtx, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    exact hs'.2.2 (Finset.eq_of_subset_of_card_le hs'.2.1 (hc.trans h.symm).le)

/-- The face of a simplex along `f` has the vertices of the simplex picked out by `f`, in the
same order. -/
theorem sub_apply {M : Type u} [TopologicalSpace M] {T : OrderedTriangulation M} {j k : ℕ}
    (σ : T.Simplex k) (s : Fin (j + 1) → Fin T.card) (f : Fin (j + 1) → Fin (k + 1))
    (hf : StrictMono f) (hs : ∀ i, σ.1 (f i) = s i) (i : Fin (j + 1)) :
    (OrderedTriangulation.Simplex.sub σ s f hf hs).1 i = σ.1 (f i) :=
  (hs i).symm

/-- The edge of a simplex between its `a`-th and `b`-th vertices starts at the `a`-th and ends at
the `b`-th. -/
theorem edge_apply {M : Type u} [TopologicalSpace M] {T : OrderedTriangulation M} {k : ℕ}
    (σ : T.Simplex k) (a b : Fin (k + 1)) (h : a < b) :
    (OrderedTriangulation.Simplex.edge σ a b h).1 0 = σ.1 a ∧
      (OrderedTriangulation.Simplex.edge σ a b h).1 1 = σ.1 b :=
  ⟨rfl, rfl⟩

/-- The triangle of a simplex on its `a`-th, `b`-th and `c`-th vertices has these three vertices,
in this order. -/
theorem triangle_apply {M : Type u} [TopologicalSpace M] {T : OrderedTriangulation M} {k : ℕ}
    (σ : T.Simplex k) (a b c : Fin (k + 1)) (h : a < b) (h' : b < c) :
    (OrderedTriangulation.Simplex.triangle σ a b c h h').1 0 = σ.1 a ∧
      (OrderedTriangulation.Simplex.triangle σ a b c h h').1 1 = σ.1 b ∧
      (OrderedTriangulation.Simplex.triangle σ a b c h h').1 2 = σ.1 c :=
  ⟨rfl, rfl, rfl⟩

/-- The three edges of a triangle of a tetrahedron are edges of the tetrahedron: the edge between
the first and the last vertex of the triangle on the vertices `0`, `2`, `3` is the edge `03`. -/
theorem edge_triangle {M : Type u} [TopologicalSpace M] {T : OrderedTriangulation M}
    (σ : T.Simplex 3) :
    OrderedTriangulation.Simplex.edge
        (OrderedTriangulation.Simplex.triangle σ 0 2 3 (by decide) (by decide)) 0 2 (by decide) =
      OrderedTriangulation.Simplex.edge σ 0 3 (by decide) ∧
    OrderedTriangulation.Simplex.edge
        (OrderedTriangulation.Simplex.triangle σ 0 2 3 (by decide) (by decide)) 1 2 (by decide) =
      OrderedTriangulation.Simplex.edge σ 2 3 (by decide) :=
  ⟨rfl, rfl⟩

/-- For the fusion rule of a group `G`, the multiplicity of a triangle `x < y < z` under an edge
colouring `λ` is `1` when `λ(xz) = λ(xy) λ(yz)`, in this order of the factors, and `0` otherwise. -/
theorem mult_ofGroup {M : Type u} [TopologicalSpace M] (T : OrderedTriangulation M) {G : Type*}
    [Group G] [DecidableEq G] (ℓ : T.Simplex 1 → G) (t : T.Simplex 2) :
    OrderedTriangulation.mult T (groupRule G) ℓ t =
      if ℓ (OrderedTriangulation.Simplex.edge t 0 2 (by decide)) =
          ℓ (OrderedTriangulation.Simplex.edge t 0 1 (by decide)) *
            ℓ (OrderedTriangulation.Simplex.edge t 1 2 (by decide)) then 1 else 0 :=
  rfl

/-- For the fusion rule of a group `G`, abelian or not, an edge colouring that is a coboundary,
`λ(xy) = h(x)⁻¹ h(y)` for a colouring `h` of the vertices, is flat: every triangle has
multiplicity `1`. -/
theorem mult_ofGroup_coboundary {M : Type u} [TopologicalSpace M] (T : OrderedTriangulation M)
    {G : Type*} [Group G] [DecidableEq G] (h : Fin T.card → G) (t : T.Simplex 2) :
    OrderedTriangulation.mult T (groupRule G) (fun e => (h (e.1 0))⁻¹ * h (e.1 1)) t =
      1 := by
  have key : (h (t.1 0))⁻¹ * h (t.1 2) =
      (h (t.1 0))⁻¹ * h (t.1 1) * ((h (t.1 1))⁻¹ * h (t.1 2)) := by
    rw [mul_assoc, mul_inv_cancel_left]
  exact if_pos key

/-- Two tetrahedra glued along a triangle, the face of the first opposite its `i`-th vertex and
the face of the second opposite its `j`-th vertex, have signs with product `(-1)^(i + j + 1)`: the
signs agree exactly when `i` and `j` have different parity. -/
theorem orientation_sign_mul_sign {M : Type u} [TopologicalSpace M] (T : OrderedTriangulation M)
    (o : OrderedTriangulation.Orientation T) (σ τ : T.Simplex 3) (i j : Fin 4) (hne : σ ≠ τ)
    (h : σ.1 ∘ i.succAbove = τ.1 ∘ j.succAbove) :
    o.sign σ * o.sign τ = (-1) ^ ((i : ℕ) + j + 1) := by
  have key : ∀ (a b : ℤˣ) (i j : Fin 4), a * (-1) ^ (i : ℕ) = -(b * (-1) ^ (j : ℕ)) →
      a * b = (-1) ^ ((i : ℕ) + j + 1) := by
    decide
  exact key _ _ i j (o.sign_coherent σ τ i j hne h)

/-- A triangle lies in at most two tetrahedra of an oriented triangulation: when three different
tetrahedra share a triangle the triangulation has no orientation. -/
theorem isEmpty_orientation_of_three {M : Type u} [TopologicalSpace M]
    (T : OrderedTriangulation M) (σ₁ σ₂ σ₃ : T.Simplex 3) (i₁ i₂ i₃ : Fin 4) (h₁₂ : σ₁ ≠ σ₂)
    (h₂₃ : σ₂ ≠ σ₃) (h₁₃ : σ₁ ≠ σ₃) (h : σ₁.1 ∘ i₁.succAbove = σ₂.1 ∘ i₂.succAbove)
    (h' : σ₂.1 ∘ i₂.succAbove = σ₃.1 ∘ i₃.succAbove) :
    IsEmpty (OrderedTriangulation.Orientation T) :=
  ⟨fun o => by
    have key : ∀ x y z : ℤˣ, x = -y → y = -z → x = -z → False := by decide
    exact key _ _ _ (o.sign_coherent σ₁ σ₂ i₁ i₂ h₁₂ h) (o.sign_coherent σ₂ σ₃ i₂ i₃ h₂₃ h')
      (o.sign_coherent σ₁ σ₃ i₁ i₃ h₁₃ (h.trans h'))⟩

/-- Reversing an orientation gives an orientation: the opposite signs are again coherent. -/
theorem exists_orientation_neg {M : Type u} [TopologicalSpace M] (T : OrderedTriangulation M)
    (o : OrderedTriangulation.Orientation T) :
    ∃ o' : OrderedTriangulation.Orientation T, ∀ σ, o'.sign σ = -o.sign σ :=
  ⟨⟨fun σ => -o.sign σ, fun σ τ i j hne h => by
    rw [neg_mul, neg_mul, o.sign_coherent σ τ i j hne h]⟩, fun _ => rfl⟩

/-- The two tetrahedra of `∂Δ⁴` that omit `e₃` and `e₄` share the triangle `e₀ e₁ e₂`, the face
opposite the last vertex of each, and have opposite signs in the boundary orientation. -/
theorem boundaryFourSimplexOrientation_sign_ne :
    boundaryFourSimplexOrientation.sign (tetrahedronEquiv.symm ⟨(3 : Fin 5).succAbove,
        fun _ _ h => (Fin.strictMono_succAbove 3) h⟩) ≠
      boundaryFourSimplexOrientation.sign (tetrahedronEquiv.symm ⟨(4 : Fin 5).succAbove,
        fun _ _ h => (Fin.strictMono_succAbove 4) h⟩) := by
  decide +kernel

/-- Outside the source's closed 3-manifolds: a triangulation without tetrahedra (a complex of
lower dimension, the empty one) has exactly one orientation, the empty family of signs, of which
the coherence law asks nothing. -/
theorem orientation_unique_of_isEmpty {M : Type u} [TopologicalSpace M]
    (T : OrderedTriangulation M) [IsEmpty (T.Simplex 3)] :
    ∃ o : OrderedTriangulation.Orientation T, ∀ o' : OrderedTriangulation.Orientation T, o' = o :=
  ⟨⟨fun σ => isEmptyElim σ, fun σ => isEmptyElim σ⟩, fun o' => by
    obtain ⟨s, hs⟩ := o'
    congr 1
    exact funext fun σ => isEmptyElim σ⟩

/-- In the source's setting an orientation is fixed by one sign. If any two tetrahedra are joined
by a chain of tetrahedra, each sharing a triangle with the next, as in a connected closed
3-manifold, then two orientations with the same sign on one tetrahedron are equal. -/
theorem orientation_eq_of_sign_eq {M : Type u} [TopologicalSpace M] (T : OrderedTriangulation M)
    (hT : ∀ σ τ : T.Simplex 3, Relation.ReflTransGen
      (fun a b : T.Simplex 3 => ∃ i j : Fin 4, a.1 ∘ i.succAbove = b.1 ∘ j.succAbove) σ τ)
    (o o' : OrderedTriangulation.Orientation T) (σ : T.Simplex 3) (h : o.sign σ = o'.sign σ) :
    o = o' := by
  have key : ∀ τ, o.sign τ = o'.sign τ := fun τ => by
    induction hT σ τ with
    | refl => exact h
    | @tail a b _ hab ih =>
      obtain ⟨i, j, hij⟩ := hab
      by_cases hne : a = b
      · exact hne ▸ ih
      · have h₁ := orientation_sign_mul_sign T o a b i j hne hij
        have h₂ := orientation_sign_mul_sign T o' a b i j hne hij
        rw [ih] at h₁
        exact mul_left_cancel (h₁.trans h₂.symm)
  obtain ⟨s, hs⟩ := o
  obtain ⟨s', hs'⟩ := o'
  congr 1
  exact funext key

/-- Any two tetrahedra of `∂Δ⁴` have a common triangle. -/
theorem exists_succAbove_comp_eq : ∀ k l : Fin 5, ∃ i j : Fin 4,
    k.succAbove ∘ i.succAbove = l.succAbove ∘ j.succAbove := by
  decide +kernel

/-- The source's kind of example: the 3-sphere `∂Δ⁴` has exactly two orientations, the boundary
orientation and its opposite. -/
theorem boundaryFourSimplex_orientation_eq_or_neg (o : boundaryFourSimplex.Orientation) :
    (∀ σ, o.sign σ = boundaryFourSimplexOrientation.sign σ) ∨
      ∀ σ, o.sign σ = -boundaryFourSimplexOrientation.sign σ := by
  have hc := boundaryFourSimplex_card
  have hT : ∀ σ τ : boundaryFourSimplex.Simplex 3, Relation.ReflTransGen
      (fun a b : boundaryFourSimplex.Simplex 3 =>
        ∃ i j : Fin 4, a.1 ∘ i.succAbove = b.1 ∘ j.succAbove) σ τ := fun σ τ => by
    obtain ⟨k, hk⟩ := exists_eq_succAbove (Fin.cast hc ∘ σ.1) fun _ _ hab => σ.2.1 hab
    obtain ⟨l, hl⟩ := exists_eq_succAbove (Fin.cast hc ∘ τ.1) fun _ _ hab => τ.2.1 hab
    obtain ⟨i, j, hij⟩ := exists_succAbove_comp_eq k l
    refine Relation.ReflTransGen.single ⟨i, j, funext fun m => Fin.cast_injective hc ?_⟩
    have h₁ := congrFun hk (i.succAbove m)
    have h₂ := congrFun hl (j.succAbove m)
    have h₃ := congrFun hij m
    simp only [Function.comp_apply] at h₁ h₂ h₃ ⊢
    rw [h₁, h₂, h₃]
  let σ₀ : boundaryFourSimplex.Simplex 3 := tetrahedronEquiv.symm ⟨(4 : Fin 5).succAbove,
    fun _ _ h => (Fin.strictMono_succAbove 4) h⟩
  have hpm : ∀ a b : ℤˣ, a = b ∨ a = -b := by decide
  rcases hpm (o.sign σ₀) (boundaryFourSimplexOrientation.sign σ₀) with h | h
  · exact Or.inl fun σ => by
      rw [orientation_eq_of_sign_eq boundaryFourSimplex hT o boundaryFourSimplexOrientation σ₀ h]
  · obtain ⟨o', ho'⟩ := exists_orientation_neg boundaryFourSimplex boundaryFourSimplexOrientation
    exact Or.inr fun σ => by
      rw [orientation_eq_of_sign_eq boundaryFourSimplex hT o o' σ₀ (h.trans (ho' σ₀).symm), ho']

end SixjStateSum.Sanity

end
