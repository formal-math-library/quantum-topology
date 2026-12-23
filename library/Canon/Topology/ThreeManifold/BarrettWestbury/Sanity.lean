import Canon.Topology.ThreeManifold.BarrettWestbury
import Canon.CategoryTheory.Monoidal.Spherical.Basic.Sanity
import Canon.CategoryTheory.Monoidal.Spherical.Semisimple.Sanity
import Mathlib.GroupTheory.Perm.Sign

noncomputable section

namespace CategoryTheory.PivotalCategory.BarrettWestburySanity

open CategoryTheory MonoidalCategory

universe v u

section HomCongr

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] (k : Type v)
  [Field k] [Linear k C]

/-- Characterisation: the isomorphism `H(a,b,c) → H(a',b',c')` induced by `φ_a, φ_b, φ_c` is
`α ↦ φ_b⁻¹ ≫ α ≫ (φ_a ⊗ φ_c)` (BW Definition 3.1). -/
theorem homCongr_tensorIso_apply {a a' b b' c c' : C} (φa : a ≅ a') (φb : b ≅ b')
    (φc : c ≅ c') (α : b ⟶ a ⊗ c) :
    Linear.homCongr k φb (φa ⊗ᵢ φc) α = φb.inv ≫ α ≫ (φa.hom ⊗ₘ φc.hom) := by
  simp only [Linear.homCongr_apply, tensorIso_hom, Category.assoc]

/-- Degenerate case: identity isomorphisms induce the identity of `H(a,b,c) = Hom(b, a ⊗ c)`. -/
theorem homCongr_refl {a b c : C} (α : b ⟶ a ⊗ c) :
    Linear.homCongr k (Iso.refl b) (Iso.refl a ⊗ᵢ Iso.refl c) α = α := by
  simp only [Linear.homCongr_apply, Iso.refl_inv, tensorIso_hom, Iso.refl_hom, id_tensorHom_id,
    Category.comp_id, Category.id_comp]

end HomCongr

section Generic

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [LeftRigidCategory C]
  [PivotalCategory C] [Preadditive C] (k : Type v) [Field k] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- The label `e_ij ∈ J` of the edge `i < j` of a labelled tetrahedron, as an object. -/
abbrev edgeLabel {J : Set C} (l : SimplexLabelling 3 J) (i j : Fin 4) (h : i < j := by decide) :
    C :=
  (l ⟨(i, j), h⟩).1

/-- Characterisation: `Z₊` of the tetrahedron labelled `l` is the 6j-symbol of `A` with
`(a, b, c, d, e, f) = (e₀₁, e₀₂, e₁₂, e₂₃, e₁₃, e₀₃)`: paired with `α ⊗ γ` through the trace
pairings, `Z₊(β ⊗ δ)` is `tr_L(β (1 ⊗ δ) (α ⊗ 1) γ)`. -/
theorem sixjPartitionFunction_pos_pairing [IsNondegenerateSpherical C k] (J : Set C)
    (l : SimplexLabelling 3 J) (β : edgeLabel l 0 3 ⟶ edgeLabel l 2 3 ⊗ edgeLabel l 0 2)
    (δ : edgeLabel l 0 2 ⟶ edgeLabel l 1 2 ⊗ edgeLabel l 0 1)
    (α : edgeLabel l 2 3 ⊗ edgeLabel l 1 2 ⟶ edgeLabel l 1 3)
    (γ : edgeLabel l 1 3 ⊗ edgeLabel l 0 1 ⟶ edgeLabel l 0 3) :
    TensorProduct.dualDistrib k _ _ (TensorProduct.map
      (homDualEquiv k (edgeLabel l 2 3 ⊗ edgeLabel l 1 2) (edgeLabel l 1 3)).toLinearMap
      (homDualEquiv k (edgeLabel l 1 3 ⊗ edgeLabel l 0 1) (edgeLabel l 0 3)).toLinearMap
      ((sixjPartitionFunction k J).pos l (TensorProduct.tmul k β δ))) (TensorProduct.tmul k α γ) =
      unitScalar C k (leftTrace (β ≫ edgeLabel l 2 3 ◁ δ ≫ (α_ _ _ _).inv ≫
        α ▷ edgeLabel l 0 1 ≫ γ)) :=
  SemisimpleSphericalSanity.sixjPlus_pairing k β δ α γ

/-- Characterisation: `Z₋` of the tetrahedron labelled `l` is the 6j-symbol of `-A` in the same
slots: paired with `β ⊗ δ` through the trace pairings, `Z₋(α ⊗ γ)` is
`tr_L(γ (α ⊗ 1) (1 ⊗ δ) β)`. -/
theorem sixjPartitionFunction_neg_pairing [IsNondegenerateSpherical C k] (J : Set C)
    (l : SimplexLabelling 3 J) (α : edgeLabel l 1 3 ⟶ edgeLabel l 2 3 ⊗ edgeLabel l 1 2)
    (γ : edgeLabel l 0 3 ⟶ edgeLabel l 1 3 ⊗ edgeLabel l 0 1)
    (β : edgeLabel l 2 3 ⊗ edgeLabel l 0 2 ⟶ edgeLabel l 0 3)
    (δ : edgeLabel l 1 2 ⊗ edgeLabel l 0 1 ⟶ edgeLabel l 0 2) :
    TensorProduct.dualDistrib k _ _ (TensorProduct.map
      (homDualEquiv k (edgeLabel l 2 3 ⊗ edgeLabel l 0 2) (edgeLabel l 0 3)).toLinearMap
      (homDualEquiv k (edgeLabel l 1 2 ⊗ edgeLabel l 0 1) (edgeLabel l 0 2)).toLinearMap
      ((sixjPartitionFunction k J).neg l (TensorProduct.tmul k α γ))) (TensorProduct.tmul k β δ) =
      unitScalar C k (leftTrace (γ ≫ α ▷ edgeLabel l 0 1 ≫ (α_ _ _ _).hom ≫
        edgeLabel l 2 3 ◁ δ ≫ β)) :=
  SemisimpleSphericalSanity.sixjMinus_pairing k α γ β δ

end Generic

/-- The transposition `(0 2)` sends `((1, 2, 3), +)` to `((-3, -2, -1), -)`: odd
permutations dualise the labels and flip the sign. -/
theorem triangleBaseAction_swap :
    triangleBaseAction (Neg.neg : ℤ → ℤ) (Equiv.swap 0 2) (![1, 2, 3], 1) =
      (![-3, -2, -1], -1) := by
  have hs : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 2) = -1 := Equiv.Perm.sign_swap (by decide)
  have h1 : (-1 : ℤˣ) ≠ 1 := by decide
  refine Prod.ext (funext fun i => ?_) ?_
  · fin_cases i <;>
      simp only [triangleBaseAction, Fin.isValue, hs, h1, ↓reduceIte, Equiv.symm_swap,
        Equiv.swap_apply_def, mul_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, one_ne_zero,
        Fin.reduceEq, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Int.reduceNeg,
        Nat.succ_eq_add_one, Nat.reduceAdd]
  · simp only [triangleBaseAction, Fin.isValue, hs, neg_units_ne_self, ↓reduceIte,
      Equiv.symm_swap, mul_one]

/-- Degenerate case: the identity permutation fixes every point of the base. -/
theorem triangleBaseAction_one {I : Type*} (dual : I → I) (p : (Fin 3 → I) × ℤˣ) :
    triangleBaseAction dual 1 p = p := by
  simp only [triangleBaseAction, Equiv.Perm.sign_one, ↓reduceIte, one_mul]
  rfl

/-- Characterisation: for an involutive `dual`, `triangleBaseAction` is an action of `S₃`,
`(σ τ) · p = σ · (τ · p)`. -/
theorem triangleBaseAction_mul {I : Type*} (d : I → I) (hd : Function.Involutive d)
    (σ τ : Equiv.Perm (Fin 3)) (p : (Fin 3 → I) × ℤˣ) :
    triangleBaseAction d (σ * τ) p = triangleBaseAction d σ (triangleBaseAction d τ p) := by
  obtain ⟨x, s⟩ := p
  have hd' : ∀ y, d (d y) = y := hd
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ <;>
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hτ | hτ <;>
  · simp only [triangleBaseAction, Equiv.Perm.mul_def, Equiv.Perm.sign_trans, hσ, hτ, mul_neg,
      mul_one, neg_neg, neg_units_ne_self, ↓reduceIte, Equiv.symm_trans, Equiv.trans_apply,
      neg_mul, one_mul, hd']

section Tw

open SphericalSanity

variable {k : Type} [Field k] {G : Type} [Group G] {χ : G →* kˣ}

/-- `Hom(X, Y) ≅ k` in `Tw` when the degrees agree. -/
def homEquivOfEq {X Y : Tw k G χ} (h : X.as = Y.as) : (X ⟶ Y) ≃ₗ[k] k where
  toFun := v
  invFun := ofEq h
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- `Hom(X, Y)` is a line in `Tw` when the degrees agree. -/
theorem finrank_hom_tw {X Y : Tw k G χ} (h : X.as = Y.as) : Module.finrank k (X ⟶ Y) = 1 := by
  rw [(homEquivOfEq h).finrank_eq, Module.finrank_self]

/-- In `Tw`, the `+` fibre `V(x)` of the bundle over `(x, +1)` is a line when
`x₁⁻¹ = x₀ x₂` (through `obj`). -/
theorem finrank_triangleBundle_pos_tw {I : Type*} (obj : I → Tw k G χ) (x : Fin 3 → I)
    (h : (obj (x 1)).as⁻¹ = (obj (x 0)).as * (obj (x 2)).as) :
    Module.finrank k (triangleBundle k obj (x, 1)) = 1 := by
  rw [triangleBundle, triangleStateSpace, if_pos rfl]
  exact finrank_hom_tw h

/-- In `Tw`, the `-` fibre `V*(x)` over `(x, -1)` is a line under the same condition. -/
theorem finrank_triangleBundle_neg_tw {I : Type*} (obj : I → Tw k G χ) (x : Fin 3 → I)
    (h : (obj (x 1)).as⁻¹ = (obj (x 0)).as * (obj (x 2)).as) :
    Module.finrank k (triangleBundle k obj (x, -1)) = 1 := by
  rw [triangleBundle, triangleStateSpace, if_neg (show (-1 : ℤˣ) ≠ 1 by decide)]
  have : FiniteDimensional k ((ᘁ(obj (x 1))) ⟶ obj (x 0) ⊗ obj (x 2)) :=
    finiteDimensional_hom_tw _ _
  exact Subspace.dual_finrank_eq.trans (finrank_hom_tw h)

end Tw

/-- The standard 2-simplex `Δ²` on the vertices `0 < 1 < 2`, every edge labelled `()`. -/
def triangleComplex : LabelledSimplicialComplex (Fin 3) Unit where
  faces := {s | s.Nonempty}
  isRelLowerSet_faces := fun _ hs => ⟨hs, fun _ _ hb => hb⟩
  lt := (· < ·)
  exists_mem_of_lt {v w} _ := ⟨{v, w}, Finset.insert_nonempty _ _, Finset.mem_insert_self _ _,
    Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  irrefl := lt_irrefl
  trans _ _ _ _ _ _ _ _ := lt_trans
  total _ _ _ _ _ _ h := lt_or_gt_of_ne h
  label _ := ()

/-- `Δ²` has no tetrahedra (no strictly increasing `Fin 4 → Fin 3`). -/
instance : IsEmpty (triangleComplex.OrderedSimplex 3) :=
  ⟨fun τ => by
    have hmono : StrictMono τ.1 := fun i j h => τ.2.1 i j h
    have := Fintype.card_le_of_injective _ hmono.injective
    simp only [Fintype.card_fin, Nat.reduceLeDiff] at this⟩

/-- On `Δ²` with `H = ℚ²`, the lone triangle lies in no tetrahedron, so it is boundary,
nothing is summed and `Z(Δ²)(β) = 1` (summing over it too would give `dim H = 2`). -/
theorem partialStateSum_triangleComplex (ε : triangleComplex.OrderedSimplex 3 → ℤˣ)
    (Z : TetrahedronPartitionFunction (fun _ _ _ : Unit => ModuleCat.of ℚ (Fin 2 → ℚ))) (β) :
    triangleComplex.partialStateSum ε Z β = 1 := by
  have hb : ∀ t : triangleComplex.OrderedSimplex 2,
      {τ : triangleComplex.OrderedSimplex 3 | ∃ i, τ.face i = t}.Subsingleton :=
    fun _ _ h => isEmptyElim (⟨_, h⟩ : {τ // _}).1
  have : IsEmpty {t : triangleComplex.OrderedSimplex 2 //
      ¬{τ : triangleComplex.OrderedSimplex 3 | ∃ i, τ.face i = t}.Subsingleton} :=
    ⟨fun t => t.2 (hb t.1)⟩
  simp only [LabelledSimplicialComplex.partialStateSum, finprod_of_isEmpty]
  rw [finsum_unique]

/-- The standard 3-simplex `Δ³` on the vertices `0 < 1 < 2 < 3`, every edge labelled
`()`. -/
def tetrahedronComplex : LabelledSimplicialComplex (Fin 4) Unit where
  faces := {s | s.Nonempty}
  isRelLowerSet_faces := fun _ hs => ⟨hs, fun _ _ hb => hb⟩
  lt := (· < ·)
  exists_mem_of_lt {v w} _ := ⟨{v, w}, Finset.insert_nonempty _ _, Finset.mem_insert_self _ _,
    Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  irrefl := lt_irrefl
  trans _ _ _ _ _ _ _ _ := lt_trans
  total _ _ _ _ _ _ h := lt_or_gt_of_ne h
  label _ := ()

/-- The tetrahedron `(0 1 2 3)` of `Δ³`. -/
def tetrahedronTop : tetrahedronComplex.OrderedSimplex 3 :=
  ⟨id, fun _ _ h => h, Finset.univ, Finset.univ_nonempty, fun _ => Finset.mem_univ _⟩

/-- `(0 1 2 3)` is the only tetrahedron of `Δ³` (a strictly increasing `Fin 4 → Fin 4` is
the identity). -/
instance : Unique (tetrahedronComplex.OrderedSimplex 3) where
  default := tetrahedronTop
  uniq τ := Subtype.ext (StrictMono.eq_id fun i j h => τ.2.1 i j h)

/-- On `Δ³` each triangle is a face of the lone tetrahedron `τ = (0 1 2 3)` only, so all
four are boundary, nothing is summed, and `Z(Δ³)(β)` is the matrix coefficient of `Z_{ε τ}` between
the boundary basis states `β (∂ᵢ τ)` (for `ε τ = +`, `⟨β ∂₀τ ⊗ β ∂₂τ| Z₊ |β ∂₁τ ⊗ β ∂₃τ⟩`). -/
theorem partialStateSum_tetrahedronComplex {k : Type v} [Field k]
    {H : Unit → Unit → Unit → ModuleCat.{v} k} [∀ a b c, Module.Finite k (H a b c)]
    (ε : tetrahedronComplex.OrderedSimplex 3 → ℤˣ) (Z : TetrahedronPartitionFunction H) (β) :
    tetrahedronComplex.partialStateSum ε Z β =
      Z.coeff (tetrahedronComplex.simplexLabelling tetrahedronTop) (ε tetrahedronTop)
        fun i => β ⟨tetrahedronTop.face i, Set.subsingleton_of_subsingleton⟩ := by
  have : IsEmpty {t : tetrahedronComplex.OrderedSimplex 2 //
      ¬{τ : tetrahedronComplex.OrderedSimplex 3 | ∃ i, τ.face i = t}.Subsingleton} :=
    ⟨fun t => t.2 Set.subsingleton_of_subsingleton⟩
  rw [LabelledSimplicialComplex.partialStateSum, finsum_unique, finprod_unique]
  simp only [Set.subsingleton_of_subsingleton, ↓reduceDIte]
  rfl

open scoped Classical in
/-- Characterisation: when every triangle of `X` is interior (a face of at least two tetrahedra),
there are no boundary states, every triangle state is summed over, and `Z(X)(β)` is the state sum
`Σ_states ∏_τ Z_{ε τ}` of `X` (a product over the interior states would differ from it). -/
theorem partialStateSum_eq_stateSum {k : Type v} [Field k] {ι I : Type*} [DecidableEq ι]
    {H : I → I → I → ModuleCat.{v} k} [∀ a b c, Module.Finite k (H a b c)]
    (X : LabelledSimplicialComplex ι I) (ε : X.OrderedSimplex 3 → ℤˣ)
    (Z : TetrahedronPartitionFunction H)
    (hX : ∀ t : X.OrderedSimplex 2,
      ¬{τ : X.OrderedSimplex 3 | ∃ i, τ.face i = t}.Subsingleton) (β) :
    X.partialStateSum ε Z β = X.stateSum ε Z := by
  let e : (∀ t : {t : X.OrderedSimplex 2 //
      ¬{τ : X.OrderedSimplex 3 | ∃ i, τ.face i = t}.Subsingleton},
      Fin (Module.finrank k ((X.simplexLabelling (n := 2) t.1).triangleSpace H))) ≃
      ∀ t : X.OrderedSimplex 2,
        Fin (Module.finrank k ((X.simplexLabelling (n := 2) t).triangleSpace H)) :=
    ⟨fun γ t => γ ⟨t, hX t⟩, fun δ t => δ t.1, fun _ => rfl, fun _ => rfl⟩
  rw [LabelledSimplicialComplex.partialStateSum, LabelledSimplicialComplex.stateSum,
    ← finsum_comp_equiv e]
  refine finsum_congr fun γ => finprod_congr fun τ => congrArg _ (funext fun i => ?_)
  exact dif_neg (hX _)

end CategoryTheory.PivotalCategory.BarrettWestburySanity
