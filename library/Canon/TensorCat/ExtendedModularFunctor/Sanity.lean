/-
Tests for modular functors extended by a category and for their modular data.
-/
import Canon.TensorCat.ExtendedModularFunctor
import Canon.ModifiedTrace
import Canon.Bordism.ParametrizedGluing.Sanity
import Canon.Lemmas.Bordism.ComponentRestriction
import Canon.Lemmas.FurtherTheory.ExtendedModularFunctor.Moves
import Canon.Lemmas.FurtherTheory.SMoveTorus.CentralCharge
import Canon.Lemmas.TensorCat.ModularRelations
import Canon.Lemmas.TensorCat.PointedClasses
import Canon.Lemmas.TensorCat.PointedExamples
import Canon.Lemmas.TensorCat.PointedSemisimple
import Canon.Lemmas.TensorCat.PointedSimples
import Canon.Lemmas.TensorCat.VecG.CyclicThreeComplex
import Canon.Lemmas.TensorCat.VecG.GaussSum
import Canon.Lemmas.TensorCat.VecG.Modular
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.FieldTheory.RatFunc.Basic

/-!
# Tests for extended modular functors

* Values: the sphere without holes gives `End 𝟙`, with one hole labelled `V` it gives `Hom(𝟙, V)`,
  a disjoint union of two such spheres the tensor product of the two spaces, and a sphere cut
  along a circle the sum over the simple classes.  So all these spaces are finite-dimensional.
* Normalisation: over a fusion category, where `End 𝟙 = ℂ`, the sphere without holes gives a line,
  and with one or two simple labels a line for the unit and for dual pairs, otherwise zero.
* Non-example: the category with one object whose endomorphisms are the rational functions is
  semisimple and its trivial twist is ribbon, but it has no extended modular functor, the
  endomorphisms of the unit being infinite-dimensional.
* Parameters: the trivial theory lives over a semisimple category with a ribbon twist; the
  twist by a sign on the same category is no ribbon structure.
* Spheres: on the sphere with two holes the Dehn twist about the second acts by the twist of its
  label and the half twist by the braiding; a functor in which that Dehn twist acts trivially has a
  trivial twist.  Two discs with dual labels glue with factor one.
* Example: over the category with one simple object the theory with a line for every surface has
  modular data for `r = 1`.  Non-example: with its gluings scaled by `c ≠ 1` it is no functor, by
  fusion.
* Linearity: a zero morphism at one circle acts as zero, so a zero label gives the zero space.
  A weight `n` acts by the `n`th power of the anomaly, by `1` in the trivial theory.
* Multiplying the labels at `k` circles by a number acts by its `k`th power: the spaces are linear
  in each label, not in all of them together.
* Unions and seams: traces are multiplied in a disjoint union and added over the simple objects
  along a seam.  The projections onto simple objects along two seams commute, and a seam in one part
  of a disjoint union concerns that part only.  The empty surface is a unit on the left too, and
  three surfaces may be put together in any order.
* After a full turn of the model about a hole a standard sphere is identified with the same
  morphisms up to the twist of the label.
* Empty surfaces: their numbers are multiplied in a disjoint union, and a weight `n` multiplies them
  by the `n`th power of the anomaly.
* A real modular category: over the three lines with braiding `ω ^ (x y)` the Dehn twist acts by
  `ω`, not `ω⁻¹`, and the half twist by the braiding; with modular data the S-move acts by the
  S-matrix divided by `r`.  The half twist is anticlockwise.
* Unequal dimensions: over the four objects of the toric code with a sign on two of them the
  S-move is still `s_{ij} / r`, so the dimension in it is that of the target summand.
* Moves of genus zero: they determine the twist and tell the braiding from its inverse.  They fail
  if in the trivial theory the morphisms which permute circles change the sign.
* Linking: in a category of `ℤ/3` the loop of the S-move is the double braiding `4 ^ (x y)`, and
  times the dimension the entry of the S-matrix.
* Three holes: the Dehn twist about the middle hole and the half twist of the last two holes at
  explicit points, and their action by the twist and the braiding.
* S-move: it is realised on the flat torus glued from the standard sphere with three holes.  With
  no label on the hole its entry at `i`, `j` is `s_{ij} / r`, so modular data exist only over a
  modular category: graded spaces of `ℤ/2` with trivial braiding have none, graded spaces of `ℤ/3`
  have the entries `ω ^ (2 x y) / r`, and the trivial theory has them only for `r = 1`.
* Modular group: the space of this torus has a basis of simple objects.  In it the S-move has the
  matrix `S / r` and the inverse Dehn twist about the seam the matrix `T`.  For every functor the
  S-move squares to the charge conjugation, so its entries alone force `r ^ 2` to be the dimension,
  which is three for the graded spaces of `ℤ/3`.  The anomaly times `(S T)³` is `S²`, so it is `r`
  over the Gauss sum of the inverse twists: for these graded spaces a square root of `-1`.
-/

noncomputable section Tests

namespace TensorCat.ExtendedModularFunctorSanity

universe v u

open AlgebraicTopology CategoryTheory MonoidalCategory
open BordismB BordismB.ParametrizedSurface BordismB.ParametrizedSurfaceSanity
open BordismB.ParametrizedGluingSanity StereoSphere
open scoped TensorProduct DirectSum

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {hθ : IsRibbon θ}
  {hC : IsSemisimple C ∧ Finite (SimpleClass C)}

section Values

variable (τ : ExtendedModularFunctor C θ hθ hC)

/-- The sphere without holes gives the endomorphisms of the unit. -/
def sphereZero (l : (holes 0).index → C) :
    (τ.space (holes 0)).obj l ≃ₗ[ℂ] (𝟙_ C ⟶ 𝟙_ C) :=
  (τ.sphereIso (standard 0) l).trans
    (Linear.homCongr ℂ (Iso.refl _) (eqToIso (by simp [tensorWord, Skein.tensorWord])))

/-- The sphere with one hole labelled `V` gives `Hom(𝟙, V)`. -/
def sphereOne (V : C) :
    (τ.space (holes 1)).obj (fun _ => V) ≃ₗ[ℂ] (𝟙_ C ⟶ V) :=
  (τ.sphereIso (standard 1) _).trans
    (Linear.homCongr ℂ (Iso.refl _)
      (eqToIso (by simp [tensorWord, Skein.tensorWord]) ≪≫ ρ_ V))

include τ in
/-- So the morphisms from the unit form finite-dimensional spaces. -/
theorem finite_hom (V : C) : Module.Finite ℂ (𝟙_ C ⟶ V) :=
  Module.Finite.equiv (sphereOne τ V)

/-- Two spheres with one hole give the tensor product. -/
theorem finrank_union (V W : C) :
    Module.finrank ℂ ((τ.space (unionSurface (holes 1) (holes 1))).obj
        ((union (holes 1) (holes 1)).labels (fun _ => V) fun _ => W)) =
      Module.finrank ℂ (𝟙_ C ⟶ V) * Module.finrank ℂ (𝟙_ C ⟶ W) := by
  rw [(τ.unionIso (union (holes 1) (holes 1)) _ _).finrank_eq, Module.finrank_tensorProduct,
    (sphereOne τ V).finrank_eq, (sphereOne τ W).finrank_eq]

/-- A sphere cut along a circle: the endomorphisms of the unit are the sum over the simple
classes `i` of the spaces of two discs labelled `i` and its dual. -/
theorem nonempty_cut (l : (holes 0).index → C) :
    Nonempty ((𝟙_ C ⟶ 𝟙_ C) ≃ₗ[ℂ] ⨁ i : SimpleClass C,
      ((τ.space discOne).obj fun _ => i.out) ⊗[ℂ] ((τ.space discOne).obj fun _ => (i.out)ᘁ)) := by
  classical
  refine ⟨((sphereZero τ l).symm.trans (τ.glueIso glueDiscs l)).trans
    (DFinsupp.mapRange.linearEquiv fun i => ?_)⟩
  have e : glueDiscs.labels i.out (i.out)ᘁ l =
      (union discOne discOne).labels (fun _ => i.out) fun _ => (i.out)ᘁ := by
    funext j
    rcases j with j | j <;>
      simp [Gluing.labels, Gluing.labelsAt, Union.labels, union]
  exact (FGModuleCat.isoToLinearEquiv ((τ.space two).mapIso (eqToIso e))).trans
    (τ.unionIso (union discOne discOne) _ _)

/-- The empty surface gives a line. -/
theorem finrank_empty {C : Type} [Category.{0} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
    {hθ : IsRibbon θ} {hC : IsSemisimple C ∧ Finite (SimpleClass C)}
    (τ : ExtendedModularFunctor C θ hθ hC) (E : ParametrizedSurface) [IsEmpty E.surface.carrier]
    (l : E.index → C) : Module.finrank ℂ ((τ.space E).obj l) = 1 :=
  (τ.emptyIso E l).finrank_eq.trans (Module.finrank_self ℂ)

end Values

section Linearity

variable (τ : ExtendedModularFunctor C θ hθ hC)

open Classical in
/-- A zero morphism at one circle acts as zero, whatever stands at the other circles. -/
theorem map_update_zero (S : ParametrizedSurface) {l l' : S.index → C} (η : l ⟶ l') (j : S.index)
    (x : (τ.space S).obj l) : (τ.space S).map (Function.update η j 0 : l ⟶ l') x = 0 := by
  have h := τ.space_update_add S η j 0 0 x
  rw [add_zero] at h
  exact left_eq_add.1 h

include τ in
/-- A surface with a zero object at one of its circles has the zero space. -/
theorem eq_zero_of_label_zero (S : ParametrizedSurface) (l : S.index → C) (j : S.index)
    (hj : 𝟙 (l j) = 0) (x : (τ.space S).obj l) : x = 0 := by
  classical
  have h := map_update_zero τ S (𝟙 l) j x
  rwa [show (Function.update (𝟙 l) j 0 : l ⟶ l) = 𝟙 l from
    (congrArg (Function.update (𝟙 l) j) hj.symm).trans (Function.update_eq_self j _),
    CategoryTheory.Functor.map_id] at h

/-- A weight `n` acts by the `n`th power of the scalar of a unit of weight. -/
theorem map_weight {C : Type} [Category.{0} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
    {hθ : IsRibbon θ} {hC : IsSemisimple C ∧ Finite (SimpleClass C)}
    (τ : ExtendedModularFunctor C θ hθ hC)
    {S T : ParametrizedSurface} (f : Morphism S T) (n : ℤ) (l : T.index → C)
    (x : (τ.space S).obj fun i => l (f.perm i)) :
    τ.map { f with weight := f.weight + n } l x = (τ.anomaly : ℂ) ^ n • τ.map f l x := by
  have step : ∀ m k : ℤ, m + 1 = k → τ.map { f with weight := f.weight + k } l x =
      (τ.anomaly : ℂ) • τ.map { f with weight := f.weight + m } l x := by
    rintro m k rfl
    rw [← add_assoc]
    exact τ.map_addWeight { f with weight := f.weight + m } l x
  induction n using Int.induction_on with
  | zero =>
    have h0 : ∀ k, k = f.weight → τ.map { f with weight := k } l x = τ.map f l x := by
      rintro k rfl
      rfl
    rw [zpow_zero, one_smul]
    exact h0 _ (add_zero _)
  | succ m ih => rw [step m (m + 1) rfl, ih, smul_smul, zpow_add_one₀ τ.anomaly.ne_zero, mul_comm]
  | pred m ih =>
    rw [step (-(m : ℤ) - 1) (-(m : ℤ)) (sub_add_cancel _ _),
      ← eq_inv_smul_iff₀ τ.anomaly.ne_zero] at ih
    rw [ih, smul_smul, zpow_sub_one₀ τ.anomaly.ne_zero, mul_comm]

end Linearity

/-! ### Unions and seams -/

section Laws

variable (τ : ExtendedModularFunctor C θ hθ hC)

open Classical in
/-- **The space is multilinear in the labels**, not linear in all of them together: multiplication
of the labels at the circles of a set `s` by `z` acts by `z` to the number of these circles. -/
theorem map_smul_labels (S : ParametrizedSurface) (l : S.index → C) (z : ℂ) (s : Finset S.index)
    (x : (τ.space S).obj l) :
    (τ.space S).map (fun j => if j ∈ s then z • 𝟙 (l j) else 𝟙 (l j) : l ⟶ l) x =
      z ^ s.card • x := by
  induction s using Finset.induction_on with
  | empty =>
    have h : (fun j => if j ∈ (∅ : Finset S.index) then z • 𝟙 (l j) else 𝟙 (l j) : l ⟶ l) = 𝟙 l :=
      funext fun j => if_neg (Finset.notMem_empty j)
    rw [h, CategoryTheory.Functor.map_id]
    simp
  | insert k s hk ih =>
    have h1 := τ.space_update_smul S
      (fun j => if j ∈ s then z • 𝟙 (l j) else 𝟙 (l j) : l ⟶ l) k z (𝟙 (l k)) x
    have e1 : (Function.update (fun j => if j ∈ s then z • 𝟙 (l j) else 𝟙 (l j) : l ⟶ l) k
        (z • 𝟙 (l k)) : l ⟶ l) =
        fun j => if j ∈ insert k s then z • 𝟙 (l j) else 𝟙 (l j) := by
      funext j
      rcases eq_or_ne j k with rfl | hj
      · simp
      · simp [hj]
    have e2 : (Function.update (fun j => if j ∈ s then z • 𝟙 (l j) else 𝟙 (l j) : l ⟶ l) k
        (𝟙 (l k)) : l ⟶ l) = fun j => if j ∈ s then z • 𝟙 (l j) else 𝟙 (l j) := by
      funext j
      rcases eq_or_ne j k with rfl | hj
      · simp [hk]
      · simp [hj]
    rw [← e1, h1, e2, ih, smul_smul, Finset.card_insert_of_notMem hk, pow_succ']

/-- **Traces are multiplied in a disjoint union.** -/
theorem trace_union {S T X : ParametrizedSurface} (P : Union S T X) {l : S.index → C}
    {m : T.index → C} (η : l ⟶ l) (ξ : m ⟶ m) :
    LinearMap.trace ℂ _ ((τ.space X).map (P.labelsMap η ξ)).hom.hom =
      LinearMap.trace ℂ _ ((τ.space S).map η).hom.hom *
        LinearMap.trace ℂ _ ((τ.space T).map ξ).hom.hom := by
  rw [← LinearMap.trace_tensorProduct', ← LinearMap.trace_conj' _ (τ.unionIso P l m)]
  congr 1
  refine LinearMap.ext fun y => ?_
  obtain ⟨x, rfl⟩ := (τ.unionIso P l m).surjective y
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  exact τ.unionIso_natural P η ξ x

theorem map_eqToHom_trans (S : ParametrizedSurface) {l l' l'' : S.index → C} (h : l = l')
    (h' : l' = l'') (x : (τ.space S).obj l) :
    (τ.space S).map (eqToHom h') ((τ.space S).map (eqToHom h) x) =
      (τ.space S).map (eqToHom (h.trans h')) x := by
  subst h h'
  simp only [eqToHom_refl, CategoryTheory.Functor.map_id]
  rfl

/-- The empty surface is a unit on the left too. -/
theorem unionIso_empty_left {E S : ParametrizedSurface} [IsEmpty E.surface.carrier]
    (P : Union E S S) (P' : Union S E S) (h : ∀ x, P.homeo x = Sum.inr x)
    (hi : ∀ i, P.indexEquiv i = Sum.inr i) (h' : ∀ x, P'.homeo x = Sum.inl x)
    (hi' : ∀ i, P'.indexEquiv i = Sum.inl i) (m : E.index → C) (l : S.index → C)
    (hl : l = P.labels m l) (x : (τ.space S).obj l) :
    τ.unionIso P m l ((τ.space S).map (eqToHom hl) x) = (τ.emptyIso E m).symm 1 ⊗ₜ[ℂ] x := by
  have hl' : l = P'.labels l m := funext fun k => by simp [Union.labels, hi']
  have h2 := τ.unionIso_comm P P' (fun x => (h' x).trans (congrArg Sum.swap (h x)).symm)
    (fun i => (hi' i).trans (congrArg Sum.swap (hi i)).symm) m l (hl.symm.trans hl')
    ((τ.space S).map (eqToHom hl) x)
  rw [map_eqToHom_trans, τ.unionIso_empty P' h' hi' l m hl' x] at h2
  exact ((LinearEquiv.symm_apply_eq _).2 h2).symm

/-- A vector of three surfaces does not depend on the order in which they are put together. -/
theorem unionIso_symm_assoc {A B D X Y Z : ParametrizedSurface} (PX : Union A B X)
    (PXD : Union X D Z) (PY : Union B D Y) (PAY : Union A Y Z)
    (h : ∀ z, Equiv.sumAssoc A.surface.carrier B.surface.carrier D.surface.carrier
      (Sum.map PX.homeo id (PXD.homeo z)) = Sum.map id PY.homeo (PAY.homeo z))
    (hi : ∀ i, Equiv.sumAssoc A.index B.index D.index
      (Sum.map PX.indexEquiv id (PXD.indexEquiv i)) = Sum.map id PY.indexEquiv (PAY.indexEquiv i))
    (l : A.index → C) (m : B.index → C) (n : D.index → C)
    (hl : PXD.labels (PX.labels l m) n = PAY.labels l (PY.labels m n))
    (x : (τ.space A).obj l) (y : (τ.space B).obj m) (z : (τ.space D).obj n) :
    (τ.space Z).map (eqToHom hl)
        ((τ.unionIso PXD _ n).symm ((τ.unionIso PX l m).symm (x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z)) =
      (τ.unionIso PAY l _).symm (x ⊗ₜ[ℂ] (τ.unionIso PY m n).symm (y ⊗ₜ[ℂ] z)) := by
  have h1 := τ.unionIso_assoc PX PXD PY PAY h hi l m n hl
    ((τ.unionIso PXD _ n).symm ((τ.unionIso PX l m).symm (x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z))
  rw [LinearEquiv.apply_symm_apply, TensorProduct.map_tmul, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, LinearMap.id_apply, TensorProduct.assoc_tmul] at h1
  refine (LinearEquiv.eq_symm_apply _).2 ?_
  let e := TensorProduct.congr (LinearEquiv.refl ℂ ((τ.space A).obj l)) (τ.unionIso PY m n)
  refine e.injective (h1.symm.trans ?_)
  exact (congrArg (x ⊗ₜ[ℂ] ·) ((τ.unionIso PY m n).apply_symm_apply _)).symm

/-- The identification of a standard sphere with a space of morphisms depends on the model: after a
full turn about the `k`-th hole it differs by the twist of the label. -/
theorem sphereIso_turned {S : ParametrizedSurface} {n : ℕ} (P P' : StandardSphere S n)
    (A : List C) (V : C) (B : List C) (f : Morphism S S)
    (h : S.surface.carrier ≃ₜ S.surface.carrier) (hf : f.IsRepresentedBy h) (hw : f.weight = 0)
    (hk : P.IsTurnAt A.length h) (hP : ∀ z, P'.model z = h (P.model z)) (hp : ∀ i, f.perm i = i)
    (ho : P'.order = P.order) (l : S.index → C)
    (hs : (List.ofFn fun k => l (P.order k)) = A ++ V :: B)
    (hs' : (List.ofFn fun k => l (P'.order k)) = A ++ V :: B) (x : (τ.space S).obj l) :
    τ.sphereIso P l x ≫ eqToHom (congrArg tensorWord hs) =
      τ.sphereIso P' l x ≫ eqToHom (congrArg tensorWord hs') ≫ twistAt θ A V B := by
  obtain ⟨y, rfl⟩ := (τ.map f l).surjective x
  have hs'' : (List.ofFn fun k => l (f.perm (P.order k))) = A ++ V :: B := by
    simp only [hp, hs]
  rw [τ.ribbonData.twist P A V B f h hf hw hk l hs'' hs.symm y,
    τ.sphereIso_map P P' f h hf hw (fun z => (hP z).symm) (fun k => by rw [hp, ho]) l
      (hs''.trans hs'.symm) y]
  simp

variable {S T : ParametrizedSurface} {a b : S.index}

/-- The part of a vector of a glued surface with the simple object `i` along the seam. -/
def seamPart (G : Gluing S a b T) (l : T.index → C) (i : SimpleClass C) :
    (τ.space T).obj l →ₗ[ℂ] (τ.space S).obj (G.labels i.out (i.out)ᘁ l) :=
  DirectSum.component ℂ (SimpleClass C) (fun i => (τ.space S).obj (G.labels i.out (i.out)ᘁ l)) i ∘ₗ
    (τ.glueIso G l).toLinearMap

open Classical in
/-- The vectors with the simple object `i` along the seam. -/
def seamVec (G : Gluing S a b T) (l : T.index → C) (i : SimpleClass C) :
    (τ.space S).obj (G.labels i.out (i.out)ᘁ l) →ₗ[ℂ] (τ.space T).obj l :=
  (τ.glueIso G l).symm.toLinearMap ∘ₗ
    DirectSum.lof ℂ _ (fun i => (τ.space S).obj (G.labels i.out (i.out)ᘁ l)) i

theorem seamPart_seamVec (G : Gluing S a b T) (l : T.index → C) (i : SimpleClass C) :
    seamPart τ G l i ∘ₗ seamVec τ G l i = LinearMap.id := by
  refine LinearMap.ext fun x => ?_
  simp [seamPart, seamVec, DirectSum.component.lof_self]

theorem sum_seamVec_seamPart [Fintype (SimpleClass C)] (G : Gluing S a b T) (l : T.index → C)
    (x : (τ.space T).obj l) : ∑ i, seamVec τ G l i (seamPart τ G l i x) = x := by
  classical
  refine (τ.glueIso G l).injective ?_
  rw [map_sum]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (DirectSum.sum_univ_of (τ.glueIso G l x))
  exact (τ.glueIso G l).apply_symm_apply _

/-- The projection onto the vectors with the simple object `i` along the seam. -/
def seamProj (G : Gluing S a b T) (l : T.index → C) (i : SimpleClass C) :
    Module.End ℂ ((τ.space T).obj l) :=
  seamVec τ G l i ∘ₗ seamPart τ G l i

open Classical in
theorem seamPart_seamProj (G : Gluing S a b T) (l : T.index → C) (i j : SimpleClass C) :
    seamPart τ G l j ∘ₗ seamProj τ G l i = if i = j then seamPart τ G l j else 0 := by
  split_ifs with e
  · subst e
    rw [seamProj, ← LinearMap.comp_assoc, seamPart_seamVec, LinearMap.id_comp]
  · refine LinearMap.ext fun x => ?_
    have h : τ.glueIso G l (seamProj τ G l i x) = DirectSum.lof ℂ _
        (fun i => (τ.space S).obj (G.labels i.out (i.out)ᘁ l)) i (seamPart τ G l i x) :=
      (τ.glueIso G l).apply_symm_apply _
    exact (congrArg (fun y => y j) h).trans (DFinsupp.single_eq_of_ne (Ne.symm e))

open Classical in
theorem glueIso_seamProj (G : Gluing S a b T) (l : T.index → C) (i j : SimpleClass C)
    (x : (τ.space T).obj l) :
    τ.glueIso G l (seamProj τ G l i x) j = if i = j then τ.glueIso G l x j else 0 :=
  (LinearMap.congr_fun (seamPart_seamProj τ G l i j) x).trans (by split_ifs <;> rfl)

omit [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] in
/-- The labels of a surface to be glued are determined by their values. -/
theorem labels_eq (G : Gluing S a b T) {X Y : C} {l : T.index → C} {m : S.index → C}
    (ha : m a = X) (hb : m b = Y) (hk : ∀ k, m (G.keep k) = l k) : G.labels X Y l = m := by
  funext j
  by_cases h : ∃ k, G.keep k = j
  · simpa [Gluing.labels, Gluing.labelsAt, dif_pos h] using
      (hk h.choose).symm.trans (congrArg m h.choose_spec)
  · have hj : j = a ∨ j = b := by
      by_contra hab
      exact h (G.range_keep.superset (by simpa using hab))
    rcases hj with rfl | rfl
    · simp [Gluing.labels, Gluing.labelsAt, dif_neg h, ha]
    · simp [Gluing.labels, Gluing.labelsAt, dif_neg h, hb, G.ne.symm]

omit [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] in
theorem labels_keep (G : Gluing S a b T) (X Y : C) (l : T.index → C) (k : T.index) :
    G.labels X Y l (G.keep k) = l k := by
  have h : ∃ k', G.keep k' = G.keep k := ⟨k, rfl⟩
  simpa [Gluing.labels, Gluing.labelsAt, dif_pos h] using
    congrArg l (G.injective_keep h.choose_spec)

/-- **Traces are added over the simple objects along a seam.** -/
theorem trace_glue [Fintype (SimpleClass C)] (G : Gluing S a b T) {l : T.index → C} (η : l ⟶ l) :
    LinearMap.trace ℂ _ ((τ.space T).map η).hom.hom =
      ∑ i : SimpleClass C,
        LinearMap.trace ℂ _ ((τ.space S).map (G.labelsMap i.out (i.out)ᘁ η)).hom.hom := by
  have h (i : SimpleClass C) : seamPart τ G l i ∘ₗ ((τ.space T).map η).hom.hom =
      ((τ.space S).map (G.labelsMap i.out (i.out)ᘁ η)).hom.hom ∘ₗ seamPart τ G l i :=
    LinearMap.ext fun x => τ.glueIso_natural G η x i
  have h' : ((τ.space T).map η).hom.hom = ∑ i : SimpleClass C,
      seamVec τ G l i ∘ₗ seamPart τ G l i ∘ₗ ((τ.space T).map η).hom.hom :=
    LinearMap.ext fun x => (sum_seamVec_seamPart τ G l _).symm.trans
      (by rw [LinearMap.sum_apply]; rfl)
  rw [h', map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h, LinearMap.trace_comp_comm', LinearMap.comp_assoc, seamPart_seamVec, LinearMap.comp_id]

/-- **Seams may be looked at in any order**: when a surface is glued along two seams, the
projections onto the simple object `i` along one seam and onto `j` along the other commute. -/
theorem seamProj_comm {S S₁ S₂ T : ParametrizedSurface} {a b c d : S.index} {c₁ d₁ : S₁.index}
    {a₂ b₂ : S₂.index} (G₁ : Gluing S a b S₁) (G₁₂ : Gluing S₁ c₁ d₁ T) (G₂ : Gluing S c d S₂)
    (G₂₁ : Gluing S₂ a₂ b₂ T) (hc : G₁.keep c₁ = c) (hd : G₁.keep d₁ = d) (ha : G₂.keep a₂ = a)
    (hb : G₂.keep b₂ = b) (hk : ∀ k, G₁.keep (G₁₂.keep k) = G₂.keep (G₂₁.keep k))
    (h : ∀ x ∈ S.body, G₁₂.toFun (G₁.toFun x) = G₂₁.toFun (G₂.toFun x)) (l : T.index → C)
    (i j : SimpleClass C) : Commute (seamProj τ G₂₁ l i) (seamProj τ G₁₂ l j) := by
  classical
  have hl (i j : SimpleClass C) : G₁.labels i.out (i.out)ᘁ (G₁₂.labels j.out (j.out)ᘁ l) =
      G₂.labels j.out (j.out)ᘁ (G₂₁.labels i.out (i.out)ᘁ l) := by
    refine labels_eq G₁ ?_ ?_ fun k => ?_
    · rw [← ha, labels_keep, FurtherTheory.SMoveTorus.labels_fst]
    · rw [← hb, labels_keep, FurtherTheory.SMoveTorus.labels_snd]
    · by_cases hk' : ∃ k', G₁₂.keep k' = k
      · obtain ⟨k', rfl⟩ := hk'
        rw [hk, labels_keep, labels_keep, labels_keep]
      · have : k = c₁ ∨ k = d₁ := by
          by_contra hab
          exact hk' (G₁₂.range_keep.superset (by simpa using hab))
        rcases this with rfl | rfl
        · rw [hc, FurtherTheory.SMoveTorus.labels_fst, FurtherTheory.SMoveTorus.labels_fst]
        · rw [hd, FurtherTheory.SMoveTorus.labels_snd, FurtherTheory.SMoveTorus.labels_snd]
  have key (i j : SimpleClass C) (x : (τ.space T).obj l) :=
    τ.glueIso_comm G₁ G₁₂ G₂ G₂₁ hc hd ha hb hk h l i j (hl i j) x
  -- a vector is determined by its parts along both seams
  have ext {x y : (τ.space T).obj l} (e : ∀ i j, τ.glueIso G₂ _ (τ.glueIso G₂₁ l x i) j =
      τ.glueIso G₂ _ (τ.glueIso G₂₁ l y i) j) : x = y :=
    (τ.glueIso G₂₁ l).injective (DFinsupp.ext fun i => (τ.glueIso G₂ _).injective
      (DFinsupp.ext fun j => e i j))
  have one (i k m : SimpleClass C) (x : (τ.space T).obj l) :
      τ.glueIso G₂ _ (τ.glueIso G₂₁ l (seamProj τ G₂₁ l i x) k) m =
        if i = k then τ.glueIso G₂ _ (τ.glueIso G₂₁ l x k) m else 0 := by
    rw [glueIso_seamProj]
    split_ifs <;> simp
  have two (j k m : SimpleClass C) (x : (τ.space T).obj l) :
      τ.glueIso G₂ _ (τ.glueIso G₂₁ l (seamProj τ G₁₂ l j x) k) m =
        if j = m then τ.glueIso G₂ _ (τ.glueIso G₂₁ l x k) m else 0 := by
    rw [← key, ← key, glueIso_seamProj]
    split_ifs <;> simp
  refine LinearMap.ext fun x => ext fun k m => ?_
  change τ.glueIso G₂ _ (τ.glueIso G₂₁ l (seamProj τ G₂₁ l i (seamProj τ G₁₂ l j x)) k) m =
    τ.glueIso G₂ _ (τ.glueIso G₂₁ l (seamProj τ G₁₂ l j (seamProj τ G₂₁ l i x)) k) m
  rw [one, two, two, one]
  split_ifs <;> rfl

/-- **A seam in one part of a disjoint union** concerns that part only. -/
theorem unionIso_seamProj {S S' T X X' : ParametrizedSurface} {a b : S.index}
    (G : Gluing S a b S') (P : Union S T X) (P' : Union S' T X')
    (G' : Gluing X (P.indexEquiv.symm (.inl a)) (P.indexEquiv.symm (.inl b)) X')
    (h : ∀ x ∈ X.body, P'.homeo (G'.toFun x) = Sum.map G.toFun id (P.homeo x))
    (hk : ∀ k, P.indexEquiv (G'.keep k) = Sum.map G.keep id (P'.indexEquiv k))
    (l : S'.index → C) (m : T.index → C) (i : SimpleClass C)
    (x : (τ.space X').obj (P'.labels l m)) :
    τ.unionIso P' l m (seamProj τ G' _ i x) =
      TensorProduct.map (seamProj τ G l i) LinearMap.id (τ.unionIso P' l m x) := by
  classical
  have := hC.2
  let := Fintype.ofFinite (SimpleClass C)
  have key (j : SimpleClass C) (x : (τ.space X').obj (P'.labels l m)) :=
    τ.glueIso_union G P P' G' h hk l m j (labels_eq G' (by simp [Union.labels,
      FurtherTheory.SMoveTorus.labels_fst]) (by simp [Union.labels,
      FurtherTheory.SMoveTorus.labels_snd]) fun k => by
        rw [Union.labels, hk, Union.labels]
        rcases P'.indexEquiv k with k | k
        · exact labels_keep G _ _ _ _
        · rfl) x
  -- a tensor is determined by its parts along the seam
  have ext {y z : (τ.space S').obj l ⊗[ℂ] (τ.space T).obj m} (e : ∀ j,
      TensorProduct.map (seamPart τ G l j) LinearMap.id y =
        TensorProduct.map (seamPart τ G l j) LinearMap.id z) : y = z := by
    have s (y : (τ.space S').obj l ⊗[ℂ] (τ.space T).obj m) :
        ∑ j, TensorProduct.map (seamVec τ G l j) LinearMap.id
          (TensorProduct.map (seamPart τ G l j) LinearMap.id y) = y := by
      induction y with
      | zero => simp
      | add y z hy hz => simp only [map_add, Finset.sum_add_distrib, hy, hz]
      | tmul u v =>
        simp only [TensorProduct.map_tmul, ← TensorProduct.sum_tmul, sum_seamVec_seamPart,
          LinearMap.id_apply]
    rw [← s y, ← s z]
    exact Finset.sum_congr rfl fun j _ => by rw [e]
  refine ext fun j => (key j _).symm.trans ?_
  rw [glueIso_seamProj, ← LinearMap.comp_apply, ← TensorProduct.map_comp, seamPart_seamProj]
  split_ifs with hij
  · exact key j x
  · simp

end Laws

/-! ### Empty surfaces -/

/-- A surface without points has no boundary circles. -/
theorem isEmpty_index (E : ParametrizedSurface) [IsEmpty E.surface.carrier] : IsEmpty E.index :=
  ⟨fun i => IsEmpty.false (E.disc i 0)⟩

/-- An empty surface is the disjoint union of any two empty ones. -/
def emptyUnion (E F G : ParametrizedSurface) [IsEmpty E.surface.carrier]
    [IsEmpty F.surface.carrier] [IsEmpty G.surface.carrier] : Union E F G :=
  have := isEmpty_index E
  have := isEmpty_index F
  have := isEmpty_index G
  have : IsEmpty (E.surface.sum F.surface).carrier :=
    inferInstanceAs (IsEmpty (E.surface.carrier ⊕ F.surface.carrier))
  have := singularCohomologyB.subsingleton_of_isEmpty (X := G.surface.carrier) ℝ ℝ 1
  { homeo := { toEquiv := Equiv.equivOfIsEmpty _ _
               continuous_toFun := continuous_iff_continuousAt.2 fun x => isEmptyElim x
               continuous_invFun := continuous_iff_continuousAt.2 fun x => isEmptyElim x }
    preserves := fun x => isEmptyElim x
    indexEquiv := Equiv.equivOfIsEmpty _ _
    disc_inl := fun i => isEmptyElim i
    disc_inr := fun i => isEmptyElim i
    lagrangian_eq := Subsingleton.elim _ _ }

/-- The morphism of integer zero between two empty surfaces. -/
def emptyMorphism (E F : ParametrizedSurface) [IsEmpty E.surface.carrier]
    [IsEmpty F.surface.carrier] : Morphism E F :=
  have := isEmpty_index E
  have := isEmpty_index F
  { perm := Equiv.equivOfIsEmpty _ _
    isotopyClass := Quot.mk _ ⟨
      { toEquiv := Equiv.equivOfIsEmpty _ _
        continuous_toFun := continuous_iff_continuousAt.2 fun x => isEmptyElim x
        continuous_invFun := continuous_iff_continuousAt.2 fun x => isEmptyElim x },
      fun x => isEmptyElim x, fun i => isEmptyElim i⟩
    weight := 0 }

section Empty

variable {C : Type} [Category.{0} C] [Preadditive C] [Linear ℂ C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {hθ : IsRibbon θ} {hC : IsSemisimple C ∧ Finite (SimpleClass C)}
  (τ : ExtendedModularFunctor C θ hθ hC)

theorem emptyIso_eqToHom (E : ParametrizedSurface) [IsEmpty E.surface.carrier]
    {l l' : E.index → C} (h : l = l') (x : (τ.space E).obj l) :
    τ.emptyIso E l' ((τ.space E).map (eqToHom h) x) = τ.emptyIso E l x := by
  subst h
  rw [eqToHom_refl, CategoryTheory.Functor.map_id]
  rfl

theorem map_eqToHom_symm (S : ParametrizedSurface) {l l' : S.index → C} (h : l = l')
    (x : (τ.space S).obj l') :
    (τ.space S).map (eqToHom h) ((τ.space S).map (eqToHom h.symm) x) = x := by
  subst h
  simp only [eqToHom_refl, CategoryTheory.Functor.map_id]
  rfl

/-- The numbers of two empty surfaces are multiplied in their disjoint union. -/
theorem emptyIso_union {E F G : ParametrizedSurface}
    [IsEmpty E.surface.carrier] [IsEmpty F.surface.carrier] [IsEmpty G.surface.carrier]
    (P : Union E F G) (l : E.index → C) (m : F.index → C) (x : (τ.space G).obj (P.labels l m)) :
    LinearMap.mul' ℂ ℂ (TensorProduct.map (τ.emptyIso E l).toLinearMap
      (τ.emptyIso F m).toLinearMap (τ.unionIso P l m x)) = τ.emptyIso G _ x := by
  have := isEmpty_index E
  have := isEmpty_index G
  have hG : ∀ (l' : G.index → C) (y : (τ.space G).obj ((emptyUnion G F G).labels l' m)),
      LinearMap.mul' ℂ ℂ (TensorProduct.map (τ.emptyIso G l').toLinearMap
        (τ.emptyIso F m).toLinearMap (τ.unionIso (emptyUnion G F G) l' m y)) =
        τ.emptyIso G _ y := fun l' y => by
    have hl : l' = (emptyUnion G F G).labels l' m := funext fun i => isEmptyElim i
    obtain ⟨z, rfl⟩ : ∃ z, (τ.space G).map (eqToHom hl) z = y :=
      ⟨_, map_eqToHom_symm τ G hl y⟩
    rw [τ.unionIso_empty (emptyUnion G F G) (fun x => isEmptyElim x) (fun i => isEmptyElim i) l' m
      hl z, emptyIso_eqToHom]
    simp
  let l' : G.index → C := fun i => isEmptyElim i
  obtain rfl : l = fun i => l' ((emptyMorphism E G).perm i) := funext fun i => isEmptyElim i
  have hl : P.labels (fun i => l' ((emptyMorphism E G).perm i)) m =
      fun i => (emptyUnion G F G).labels l' m ((Morphism.id G).perm i) :=
    funext fun i => isEmptyElim i
  have h := τ.unionIso_map P (emptyUnion G F G) (emptyMorphism E G) (Morphism.id F)
    (Morphism.id G) _ _ _ ⟨_, rfl⟩ ⟨_, rfl⟩ ⟨_, rfl⟩ (fun x => isEmptyElim x)
    (fun i => isEmptyElim i) rfl l' m hl x
  have hE : (τ.emptyIso G l').toLinearMap ∘ₗ (τ.map (emptyMorphism E G) l').toLinearMap =
      (τ.emptyIso E _).toLinearMap := LinearMap.ext fun y =>
    (emptyIso_eqToHom τ G (rfl : l' = l') _).symm.trans
      (τ.emptyIso_map (emptyMorphism E G) rfl (eqToHom rfl) y)
  have hF : (τ.emptyIso F m).toLinearMap ∘ₗ (τ.map (Morphism.id F) m).toLinearMap =
      (τ.emptyIso F m).toLinearMap := LinearMap.ext fun y =>
    congrArg (τ.emptyIso F m) (τ.map_id F m y)
  have h2 : LinearMap.mul' ℂ ℂ (TensorProduct.map (τ.emptyIso E _).toLinearMap
      (τ.emptyIso F m).toLinearMap (τ.unionIso P _ m x)) = τ.emptyIso G _
        (τ.map (Morphism.id G) _ ((τ.space G).map (eqToHom hl) x)) := by
    refine Eq.trans (congrArg (LinearMap.mul' ℂ ℂ) ?_) ((congrArg (fun z => LinearMap.mul' ℂ ℂ
      (TensorProduct.map (τ.emptyIso G l').toLinearMap (τ.emptyIso F m).toLinearMap z))
        h.symm).trans (hG _ _))
    exact (LinearMap.congr_fun (congrArg₂ TensorProduct.map hE.symm hF.symm) _).trans
      (TensorProduct.map_map _ _ _ _ _).symm
  exact (h2.trans (congrArg (τ.emptyIso G _) (τ.map_id G _ _))).trans (emptyIso_eqToHom τ G hl x)

/-- Between empty surfaces a morphism of weight `n` multiplies the number by the `n`th power of the
anomaly. -/
theorem emptyIso_map_weight {E F : ParametrizedSurface} [IsEmpty E.surface.carrier]
    [IsEmpty F.surface.carrier] (f : Morphism E F) (l : F.index → C)
    (x : (τ.space E).obj fun i => l (f.perm i)) :
    τ.emptyIso F l (τ.map f l x) = (τ.anomaly : ℂ) ^ f.weight * τ.emptyIso E _ x := by
  have h := map_weight τ { f with weight := 0 } f.weight l x
  rw [zero_add] at h
  refine (congrArg (τ.emptyIso F l) h).trans ((map_smul _ _ _).trans (congrArg _ ?_))
  exact (emptyIso_eqToHom τ F (rfl : l = l) _).symm.trans
    (τ.emptyIso_map { f with weight := 0 } rfl (eqToHom rfl) x)

end Empty

/-- The category with one object and the complex rational functions as endomorphisms. -/
inductive PolyCat : Type
  | pt

/-- Its endomorphisms. -/
abbrev Coeff : Type :=
  RatFunc ℂ

instance : Category PolyCat where
  Hom _ _ := Coeff
  id _ := (1 : Coeff)
  comp f g := HMul.hMul (α := Coeff) (β := Coeff) (γ := Coeff) f g
  id_comp f := one_mul (M := Coeff) f
  comp_id f := mul_one (M := Coeff) f
  assoc f g h := mul_assoc (G := Coeff) f g h

instance : Preadditive PolyCat where
  homGroup _ _ := inferInstanceAs (AddCommGroup Coeff)
  add_comp _ _ _ f f' g := add_mul (R := Coeff) f f' g
  comp_add _ _ _ f g g' := mul_add (R := Coeff) f g g'

instance : Linear ℂ PolyCat where
  homModule _ _ := inferInstanceAs (Module ℂ Coeff)
  smul_comp _ _ _ r f g := smul_mul_assoc (β := Coeff) r f g
  comp_smul _ _ _ f r g := mul_smul_comm (β := Coeff) r f g

/-- The identity as an isomorphism of the one object. -/
def one (X Y : PolyCat) : X ≅ Y where
  hom := (1 : Coeff)
  inv := (1 : Coeff)
  hom_inv_id := one_mul (1 : Coeff)
  inv_hom_id := one_mul (1 : Coeff)

instance : MonoidalCategoryStruct PolyCat where
  tensorObj _ _ := .pt
  whiskerLeft _ {_ _} f := f
  whiskerRight f _ := f
  tensorHom f g := HMul.hMul (α := Coeff) (β := Coeff) (γ := Coeff) f g
  tensorUnit := .pt
  associator _ _ _ := one _ _
  leftUnitor _ := one _ _
  rightUnitor _ := one _ _

instance : MonoidalCategory PolyCat where
  tensorHom_def _ _ := rfl
  id_tensorHom_id _ _ := one_mul (1 : Coeff)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := mul_mul_mul_comm (G := Coeff) f₁ f₂ g₁ g₂
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality f₁ f₂ f₃ :=
    ((mul_one (M := Coeff) _).trans (mul_assoc (G := Coeff) f₁ f₂ f₃)).trans
      (one_mul (M := Coeff) _).symm
  leftUnitor_naturality f := (mul_one (M := Coeff) f).trans (one_mul (M := Coeff) f).symm
  rightUnitor_naturality f :=
    (mul_one (M := Coeff) f).trans (one_mul (M := Coeff) f).symm
  pentagon _ _ _ _ := one_mul (M := Coeff) _
  triangle _ _ := one_mul (1 : Coeff)

instance : BraidedCategory PolyCat where
  braiding _ _ := one _ _
  braiding_naturality_right _ _ _ f :=
    (mul_one (M := Coeff) f).trans (one_mul (M := Coeff) f).symm
  braiding_naturality_left f _ := (mul_one (M := Coeff) f).trans (one_mul (M := Coeff) f).symm
  hexagon_forward _ _ _ := by
    change (1 : Coeff) * ((1 : Coeff) * (1 : Coeff)) =
      (1 : Coeff) * ((1 : Coeff) * (1 : Coeff))
    rfl
  hexagon_reverse _ _ _ := by
    change (1 : Coeff) * ((1 : Coeff) * (1 : Coeff)) =
      (1 : Coeff) * ((1 : Coeff) * (1 : Coeff))
    rfl

instance (X Y : PolyCat) : ExactPairing X Y where
  coevaluation' := (1 : Coeff)
  evaluation' := (1 : Coeff)
  coevaluation_evaluation' := one_mul (M := Coeff) _
  evaluation_coevaluation' := one_mul (M := Coeff) _

instance : RightRigidCategory PolyCat where
  rightDual X := { rightDual := X, exact := inferInstance }

/-- Its trivial twist is a ribbon structure. -/
theorem isRibbon_refl_polyCat : IsRibbon (Iso.refl (𝟭 PolyCat)) := by
  refine ⟨fun _ _ => ?_, fun X => rightAdjointMate_id⟩
  change (1 : Coeff) = (1 : Coeff) * ((1 : Coeff) * ((1 : Coeff) * (1 : Coeff)))
  simp

/-- Its one object is simple, the rational functions being a field. -/
instance simple_polyCat (X : PolyCat) : Simple X where
  mono_isIso_iff_nonzero {Y} f _ := by
    refine ⟨fun hf h => ?_, fun hf => ⟨Inv.inv (α := Coeff) f, ?_, ?_⟩⟩
    · subst h
      have h1 : HMul.hMul (α := Coeff) (β := Coeff) (γ := Coeff) (inv (0 : Y ⟶ X)) (0 : Coeff) =
          (1 : Coeff) := IsIso.inv_hom_id (0 : Y ⟶ X)
      exact zero_ne_one ((mul_zero _).symm.trans h1)
    · exact mul_inv_cancel₀ (G₀ := Coeff) hf
    · exact inv_mul_cancel₀ (G₀ := Coeff) hf

/-- So the category is semisimple. -/
theorem isSemisimple_polyCat : IsSemisimple PolyCat :=
  ⟨fun X => .of_bicone (exists_bicone_simple_of_simple X)⟩

/-- Non-example. This category has no extended modular functor. -/
theorem isEmpty_polyCat (θ : 𝟭 PolyCat ≅ 𝟭 PolyCat) (hθ : IsRibbon θ)
    (hC : IsSemisimple PolyCat ∧ Finite (SimpleClass PolyCat)) :
    IsEmpty (ExtendedModularFunctor PolyCat θ hθ hC) := by
  refine ⟨fun τ => ?_⟩
  have h : Module.Finite ℂ (RatFunc ℂ) := finite_hom (C := PolyCat) (θ := θ) τ PolyCat.pt
  have := Module.Finite.of_injective
    (IsScalarTower.toAlgHom ℂ (Polynomial ℂ) (RatFunc ℂ)).toLinearMap
    (RatFunc.algebraMap_injective ℂ)
  have := Module.Finite.finite_basis (Polynomial.basisMonomials ℂ)
  exact not_finite ℕ

/-- It has one class of simple objects. -/
theorem finite_simpleClass_polyCat : Finite (SimpleClass PolyCat) := by
  refine @Finite.of_subsingleton _ ⟨fun i j => ?_⟩
  exact Quotient.out_equiv_out.1 ⟨one i.out j.out⟩

/-- The non-example is in the domain of the notion. -/
theorem isEmpty_polyCat_refl :
    IsEmpty (ExtendedModularFunctor PolyCat (Iso.refl _) isRibbon_refl_polyCat
      ⟨isSemisimple_polyCat, finite_simpleClass_polyCat⟩) :=
  isEmpty_polyCat _ _ _

section Spheres

variable (τ : ExtendedModularFunctor C θ hθ hC)

/-- The Dehn twist about the second hole as a morphism. -/
def dehn : Morphism (holes 2) (holes 2) where
  perm := _root_.Equiv.refl (Fin 2)
  isotopyClass := Quot.mk _ ⟨collarTurn (2 * Real.pi), isDiscHomeo_collarTurn exp_two_pi⟩
  weight := 0

/-- The Dehn twist of the moves is realised: the turn of the collar of the second hole. -/
theorem isTurnAt_collarTurn : (standard 2).IsTurnAt 1 (collarTurn (2 * Real.pi)) := by
  intro z
  change turnMap 2 _ _ _ (StereoSphere.model _) = _
  rw [turnMap, sphereMap_model]
  norm_num
  rfl

/-- The half twist of the moves is realised: the half twist of the two holes of `holes 2`. -/
theorem isHalfTwistAt_halfTwistMap : (standard 2).IsHalfTwistAt (standard 2) 0 halfTwistMap := by
  intro z
  change halfTwistMap (StereoSphere.model _) = _
  rw [halfTwistMap_model]
  norm_num
  rfl

/-- A half twist of two holes does nothing far from their midpoint `2k + 1`. -/
theorem isHalfTwistAt_outside {S T : ParametrizedSurface} {n : ℕ} {P : StandardSphere S n}
    {Q : StandardSphere T n} {k : ℕ} {h : S.surface.carrier ≃ₜ T.surface.carrier}
    (hh : P.IsHalfTwistAt Q k h) {z : ℂ} (hz : 2 ≤ ‖z - (2 * k + 1)‖) :
    h (P.model z) = Q.model z := by
  rw [hh z, Surface.Planar.halfTwist_outer hz]
  congr 2
  ring

/-- A turn about a hole does nothing inside the collar, on the hole itself. -/
theorem isTurnAt_inside {S : ParametrizedSurface} {n : ℕ} {P : StandardSphere S n} {k : ℕ}
    {h : S.surface.carrier ≃ₜ S.surface.carrier} (hh : P.IsTurnAt k h) {z : ℂ}
    (hz : ‖z - 2 * k‖ ≤ 1 / 2) : h (P.model z) = P.model z := by
  rw [hh z, Surface.Planar.turn_of_le (by norm_num) hz, ParametrizedSurfaceSanity.exp_two_pi]
  congr 2
  ring

/-- A turn is anticlockwise: three quarters of the way out of the collar it has gone three
quarters of the way round, from `1` to `-i`. -/
theorem isTurnAt_quarter {S : ParametrizedSurface} {n : ℕ} {P : StandardSphere S n} {k : ℕ}
    {h : S.surface.carrier ≃ₜ S.surface.carrier} (hh : P.IsTurnAt k h) :
    h (P.model ((2 * k + 21 / 40 : ℝ) : ℂ)) = P.model (2 * k - 21 / 40 * Complex.I : ℂ) := by
  rw [hh]
  congr 2
  rw [Surface.Planar.turn, show ((2 * k + 21 / 40 : ℝ) : ℂ) - 2 * k = ((21 / 40 : ℝ) : ℂ) by
    push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  norm_num [Surface.Planar.profile]
  rw [show ((2 : ℂ) * Real.pi * (3 / 4) * Complex.I) =
    Real.pi * Complex.I + (Real.pi / 2 : ℝ) * Complex.I by push_cast; ring, Complex.exp_add,
    Complex.exp_pi_mul_I]
  simp [Complex.exp_mul_I]
  ring

/-- The turn about the second hole is not one about the first. -/
theorem not_isTurnAt_zero_collarTurn : ¬ (standard 2).IsTurnAt 0 (collarTurn (2 * Real.pi)) := by
  intro h
  have h1 := isTurnAt_collarTurn ((11 / 20 : ℝ) : ℂ)
  have h2 := OnePoint.coe_injective ((standard 2).model.injective (h1.symm.trans (h _)))
  have hp : Surface.Planar.profile (1 / 2) (3 / 5) (11 / 20) = 1 / 2 := by
    norm_num [Surface.Planar.profile]
  have hq : Surface.Planar.profile (1 / 2) (3 / 5) (29 / 20) = 0 := by
    norm_num [Surface.Planar.profile]
  norm_num [Surface.Planar.turn] at h2
  rw [hp, hq] at h2
  rw [show (2 * (Real.pi : ℂ) * ((1 / 2 : ℝ) : ℂ) * Complex.I) = Real.pi * Complex.I by
    push_cast; ring, Complex.exp_pi_mul_I] at h2
  norm_num at h2

/-- The Dehn twist about the second hole acts by the twist of its label. -/
theorem map_dehn (l : Fin 2 → C)
    (hs : (List.ofFn fun k => l k) = [l 0] ++ l 1 :: [])
    (x : (τ.space (holes 2)).obj l) :
    τ.sphereIso (standard 2) l (τ.map dehn l x) = τ.sphereIso (standard 2) l x ≫
      eqToHom (congrArg tensorWord hs) ≫ twistAt θ [l 0] (l 1) [] ≫
        eqToHom (congrArg tensorWord hs.symm) := by
  refine τ.ribbonData.twist (standard 2) [l 0] (l 1) [] dehn (collarTurn (2 * Real.pi))
    ⟨isDiscHomeo_collarTurn exp_two_pi, rfl⟩ rfl isTurnAt_collarTurn l hs hs.symm x

/-- The half twist acts by the braiding. -/
theorem map_braid (l : Fin 2 → C)
    (hs : (List.ofFn fun k => l (ParametrizedSurfaceSanity.braid.perm k)) =
      [] ++ l 1 :: l 0 :: [])
    (ht : [] ++ l 0 :: l 1 :: [] = List.ofFn fun k => l k)
    (x : (τ.space (holes 2)).obj fun i => l (ParametrizedSurfaceSanity.braid.perm i)) :
    τ.sphereIso (standard 2) l (τ.map ParametrizedSurfaceSanity.braid l x) =
      τ.sphereIso (standard 2) _ x ≫ eqToHom (congrArg tensorWord hs) ≫
        braidAt [] (l 1) (l 0) [] ≫
          eqToHom (congrArg tensorWord ht) := by
  refine τ.ribbonData.braiding (standard 2) (standard 2) [] (l 1) (l 0) []
    ParametrizedSurfaceSanity.braid halfTwistMap braid_spec.1 rfl isHalfTwistAt_halfTwistMap l hs
    ht x

/-- Non-example. If the Dehn twist acts trivially, the twist is invisible on the morphisms from the
unit. -/
theorem twist_trivial_of_map_dehn_id (l : Fin 2 → C)
    (hid : ∀ x, τ.map dehn l x = x) (hs : (List.ofFn fun k => l k) = [l 0] ++ l 1 :: [])
    (u : 𝟙_ C ⟶ tensorWord ([l 0] ++ l 1 :: [])) :
    u ≫ twistAt θ [l 0] (l 1) [] = u := by
  have h := map_dehn τ l hs
    ((τ.sphereIso (standard 2) l).symm (u ≫ eqToHom (congrArg tensorWord hs.symm)))
  erw [hid, LinearEquiv.apply_symm_apply] at h
  have h' := congrArg (· ≫ eqToHom (congrArg tensorWord hs)) h
  simp at h'
  exact h'.symm.trans
    ((Category.assoc _ _ _).trans
      ((congrArg (u ≫ ·) (eqToHom_trans _ _)).trans (Category.comp_id u)))

/-- Modular data contain the data of genus zero. -/
theorem hasRibbonData_of_hasModularData {r : ℂ} (H : τ.HasModularData r) :
    HasRibbonData θ τ.space τ.map τ.unionIso τ.glueIso τ.sphereIso :=
  ⟨H.twist, H.braiding, H.fusion⟩

/-- Two discs whose labels are dual glue with factor one: the scalar of the sphere is the product of
those of the discs. -/
theorem scalar_fusion_discs (b : Bicharacter Unit ℂ) {θ : 𝟭 (Pointed b) ≅ 𝟭 (Pointed b)}
    {hθ : IsRibbon θ}
    {hC : IsSemisimple (Pointed b) ∧ Finite (SimpleClass (Pointed b))}
    (τ : ExtendedModularFunctor (Pointed b) θ hθ hC)
    {S S' X T : ParametrizedSurface} (P : StandardSphere S 1) (P' : StandardSphere S' 1)
    (U : Union S S' X)
    (G : Gluing X (U.indexEquiv.symm (.inr (P'.order 0))) (U.indexEquiv.symm (.inl (P.order 0))) T)
    (Q : StandardSphere T 0)
    (hlow : G.toFun '' (U.homeo ⁻¹' (Sum.inl '' P.lower ∪ Sum.inr '' P'.lower) ∩ X.body) ⊆ Q.lower)
    (hup : G.toFun '' (U.homeo ⁻¹' (Sum.inl '' P.upper ∪ Sum.inr '' P'.upper) ∩ X.body) ⊆ Q.upper)
    (l : T.index → Pointed b) (lS : S.index → Pointed b) (lS' : S'.index → Pointed b)
    (i : SimpleClass (Pointed b)) (hl : U.labels lS lS' = G.labels i.out (i.out)ᘁ l)
    (hS : [(i.out)ᘁ] = List.ofFn fun k => lS (P.order k))
    (hS' : [i.out] = List.ofFn fun k => lS' (P'.order k))
    (u : 𝟙_ (Pointed b) ⟶ tensorWord [(i.out)ᘁ]) (v : 𝟙_ (Pointed b) ⟶ tensorWord [i.out]) :
    letI : DecidableEq (SimpleClass (Pointed b)) := fun a c => Classical.propDecidable (a = c)
    Pointed.scalar (τ.sphereIso Q l ((τ.glueIso G l).symm
        (DirectSum.lof ℂ _ (fun i => (τ.space X).obj (G.labels i.out (i.out)ᘁ l)) i
          ((τ.space X).map (eqToHom hl) ((τ.unionIso U lS lS').symm
            ((τ.sphereIso P lS).symm (u ≫ eqToHom (congrArg tensorWord hS)) ⊗ₜ[ℂ]
              (τ.sphereIso P' lS').symm (v ≫ eqToHom (congrArg tensorWord hS')))))))) =
      Pointed.scalar u * Pointed.scalar v := by
  refine (congrArg Pointed.scalar (τ.ribbonData.fusion (n := 0) (m := 0) P P' U G Q hlow hup
    (fun k => k.elim0) (fun k => k.elim0) l lS lS' i [] [] hl hS hS' rfl u v)).trans ?_
  simp [contractWord]

end Spheres

section Words

variable {D : Type u} [Category.{v} D] [MonoidalCategory D]

/-- The product of no letters is the unit, of two letters ends in the unit. -/
theorem tensorWord_values (V W : D) :
    tensorWord ([] : List D) = 𝟙_ D ∧ tensorWord [V, W] = V ⊗ (W ⊗ 𝟙_ D) :=
  ⟨rfl, rfl⟩

/-- Functoriality: identities go to the identity. -/
theorem tensorWordMap_id : ∀ {n : ℕ} (f : Fin n → D),
    tensorWordMap (fun k => 𝟙 (f k)) = 𝟙 (tensorWord (List.ofFn f))
  | 0, f => by simp [tensorWordMap]
  | _ + 1, f => by
    rw [tensorWordMap, tensorWordMap_id fun k => f k.succ]
    refine (congrArg (eqToHom _ ≫ ·) ((congrArg (· ≫ eqToHom _)
      (MonoidalCategory.id_tensorHom_id _ _)).trans (Category.id_comp _))).trans ?_
    exact eqToHom_trans _ _

/-- A trivial twist acts trivially on every letter. -/
theorem twistAt_refl : ∀ (A : List D) (V : D) (B : List D),
    twistAt (Iso.refl (𝟭 D)) A V B = 𝟙 _
  | [], V, B => by simp [twistAt]; rfl
  | U :: A, V, B => by simp [twistAt, twistAt_refl A V B]; rfl

/-- For a trivial twist the evaluation on the other side is the braiding followed by
the evaluation. -/
theorem rightEval_refl [BraidedCategory D] [RightRigidCategory D] (X : D) :
    rightEval (Iso.refl (𝟭 D)) X = (β_ X Xᘁ).hom ≫ ε_ X Xᘁ := by
  simp [rightEval]

/-- The evaluation on the other side is that of the modified traces. -/
theorem rightEval_eq_twistedEvaluation [BraidedCategory D] [RightRigidCategory D]
    (θ : 𝟭 D ≅ 𝟭 D) (X : D) : rightEval θ X = ModifiedTrace.twistedEvaluation θ X :=
  rfl

/-- The twist and the braiding act on the named letters. -/
theorem letterwise_values [BraidedCategory D] (θ : 𝟭 D ≅ 𝟭 D) (U V W : D) :
    twistAt θ [U] V [] = U ◁ (θ.hom.app V ▷ 𝟙_ D) ∧
      braidAt [U] V W [] = U ◁ braidAt [] V W [] :=
  ⟨rfl, rfl⟩

end Words

section Linking

attribute [local instance] Pointed.fact_prime_seven

/-- In the category of `2 ^ (x y)` on `ℤ/3` with its twist the evaluation on the other side is the
scalar one. -/
theorem scalar_rightEval_bicharThree (x : ZMod 3) :
    Pointed.scalar (rightEval Pointed.twistThree (⟨x⟩ : Pointed Pointed.bicharThree)) = 1 := by
  rw [rightEval, Pointed.scalar_comp, Pointed.scalar_comp, Pointed.scalar_whiskerRight,
    Pointed.twistThree, Pointed.scalar_autOfUnits_hom_app, Pointed.scalar_braiding_hom,
    Pointed.scalar_evaluation]
  revert x
  decide

/-- There a strand `x` linked once by a strand `y` is the double braiding `4 ^ (x y)`. -/
theorem scalar_loopMap_bicharThree (x y : ZMod 3) :
    Pointed.scalar (loopMap Pointed.twistThree (⟨x⟩ : Pointed Pointed.bicharThree) ⟨y⟩) =
      4 ^ (x.val * y.val) := by
  simp only [loopMap, Pointed.scalar_comp, Pointed.scalar_whiskerLeft, Pointed.scalar_whiskerRight,
    Pointed.scalar_tensorHom, Pointed.scalar_associator_hom, Pointed.scalar_associator_inv,
    Pointed.scalar_leftUnitor_hom, Pointed.scalar_leftUnitor_inv, Pointed.scalar_coevaluation,
    Pointed.scalar_braiding_hom, scalar_rightEval_bicharThree, Pointed.deg_rightDual]
  revert x y
  decide

/-- The coefficient of the S-move at two classes `a`, `c`, the dimension of `c` times the loop of
`a` around `c`, is the entry of the S-matrix. -/
theorem dim_mul_loopMap_eq_sMatrix_bicharThree (a c : SimpleClass (Pointed Pointed.bicharThree)) :
    ribbonScalarDim (ZMod 7) Pointed.twistThree c.out *
        Pointed.scalar (loopMap Pointed.twistThree a.out c.out) =
      sMatrix (ZMod 7) Pointed.twistThree a c := by
  rw [show a.out = (⟨Pointed.simpleClassEquiv a⟩ : Pointed Pointed.bicharThree) from
      congrArg Pointed.mk (Pointed.deg_out a),
    show c.out = (⟨Pointed.simpleClassEquiv c⟩ : Pointed Pointed.bicharThree) from
      congrArg Pointed.mk (Pointed.deg_out c),
    scalar_loopMap_bicharThree, ribbonScalarDim, Pointed.endScalar_ribbonDim,
    Pointed.twistThree, Pointed.sMatrix_autOfUnits, Pointed.scalar_autOfUnits_hom_app]
  generalize Pointed.simpleClassEquiv a = x
  generalize Pointed.simpleClassEquiv c = y
  revert x y
  decide

/-- So the loop is not the identity scalar. -/
theorem scalar_loopMap_bicharThree_ne_one :
    Pointed.scalar (loopMap Pointed.twistThree (⟨1⟩ : Pointed Pointed.bicharThree) ⟨1⟩) ≠ 1 := by
  rw [scalar_loopMap_bicharThree]
  decide

end Linking

section Trivial

/-- The trivial bicharacter on the trivial group with values in `ℂ`. -/
def unitBichar : Bicharacter Unit ℂ where
  toFun _ _ := 1
  map_add_left _ _ _ := (one_mul _).symm
  map_add_right _ _ _ := (one_mul _).symm

/-- The category with one simple object and the complex numbers as its endomorphisms. -/
abbrev UnitCat : Type :=
  Pointed unitBichar

/-- Its trivial twist. -/
abbrev unitTwist : 𝟭 UnitCat ≅ 𝟭 UnitCat :=
  Iso.refl _

/-- It is a ribbon structure. -/
theorem isRibbon_unitTwist : IsRibbon unitTwist := by
  refine ⟨fun _ _ => Pointed.hom_ext ?_, fun _ => rightAdjointMate_id⟩
  change (1 : ℂ) = 1 * (1 * (1 * 1))
  norm_num

/-- The category is semisimple. -/
theorem isSemisimple_unitCat : IsSemisimple UnitCat :=
  Pointed.isSemisimple

/-- **Non-example.**  The twist by the sign `-1` on every object is no ribbon structure, so this
category with that twist is outside the notion. -/
theorem not_isRibbon_negTwist :
    ¬ IsRibbon (Pointed.autOfUnits (b := unitBichar) fun _ => (-1 : ℂˣ)) := by
  intro h
  have h1 := congrArg Units.val ((Pointed.isTwist_autOfUnits_iff _).1 h.1 () ())
  simp [unitBichar] at h1
  norm_num at h1

/-- Every morphism of this category is a scalar. -/
def scalarEquiv (x y : UnitCat) : (x ⟶ y) ≃ₗ[ℂ] ℂ where
  toFun := Pointed.scalar
  invFun c := Pointed.ofScalar c (Subsingleton.elim _ _)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := Pointed.hom_ext rfl
  right_inv _ := rfl

/-- It has one class of simple objects. -/
instance : Unique (SimpleClass UnitCat) :=
  (Pointed.simpleClassEquiv (b := unitBichar)).unique

/-- So the category is semisimple with finitely many simple objects. -/
theorem unitSetting : IsSemisimple UnitCat ∧ Finite (SimpleClass UnitCat) :=
  ⟨isSemisimple_unitCat, inferInstance⟩

/-- A morphism from an equality of objects is the scalar one. -/
theorem scalar_eqToHom {x y : UnitCat} (h : x = y) : Pointed.scalar (eqToHom h) = 1 := by
  subst h
  exact Pointed.scalar_id x

/-- A morphism of labels from an equality is the scalar one on every circle. -/
theorem scalar_eqToHom_apply {ι : Type} {l l' : ι → UnitCat} (h : l = l') (i : ι) :
    Pointed.scalar (eqToHom h i) = 1 := by
  subst h
  exact Pointed.scalar_id (l i)

open Classical in
/-- The product of the scalars of a morphism of labels. -/
def labelProd {ι : Type} [Finite ι] {l l' : ι → UnitCat} (η : l ⟶ l') : ℂ :=
  letI := Fintype.ofFinite ι
  ∏ i, Pointed.scalar (η i)

theorem labelProd_eqToHom {ι : Type} [Finite ι] {l l' : ι → UnitCat} (h : l = l') :
    labelProd (eqToHom h) = 1 :=
  Finset.prod_eq_one fun i _ => scalar_eqToHom_apply h i

theorem labelProd_comp_equiv {ι κ : Type} [Finite ι] [Finite κ] (e : ι ≃ κ)
    {l l' : κ → UnitCat} (η : l ⟶ l') :
    labelProd (l := fun i => l (e i)) (l' := fun i => l' (e i)) (fun i => η (e i)) =
      labelProd η := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  simp only [labelProd]
  convert Equiv.prod_comp e fun k => Pointed.scalar (η k)

/-- A morphism between the products of letters is the product of their scalars. -/
theorem scalar_tensorWordMap : ∀ {n : ℕ} {f g : Fin n → UnitCat} (η : ∀ k, f k ⟶ g k),
    Pointed.scalar (tensorWordMap η) = ∏ k, Pointed.scalar (η k)
  | 0, _, _, _ => by
    rw [tensorWordMap, scalar_eqToHom]
    simp
  | _ + 1, _, _, η => by
    rw [tensorWordMap, Pointed.scalar_comp, Pointed.scalar_comp, scalar_eqToHom, scalar_eqToHom,
      Pointed.scalar_tensorHom, scalar_tensorWordMap fun k => η k.succ, Fin.prod_univ_succ]
    ring

/-- The morphisms of labels of a glued surface act with the same product of scalars. -/
theorem labelProd_labelsMap {S T : ParametrizedSurface} {a b : S.index} (G : Gluing S a b T)
    (X Y : UnitCat) {l l' : T.index → UnitCat} (η : l ⟶ l') :
    labelProd (G.labelsMap X Y η) = labelProd η := by
  classical
  let := Fintype.ofFinite S.index
  let := Fintype.ofFinite T.index
  have hkeep : ∀ k, Pointed.scalar (G.labelsMap X Y η (G.keep k)) = Pointed.scalar (η k) := by
    intro k
    suffices ∀ F, F = Pi.eval (fun _ => UnitCat) k →
        Pointed.scalar (F.map η) = Pointed.scalar (η k) by
      refine this (G.labelsAt X Y (G.keep k)) ?_
      have h : ∃ k', G.keep k' = G.keep k := ⟨k, rfl⟩
      rw [Gluing.labelsAt, dif_pos h, G.injective_keep h.choose_spec]
    rintro _ rfl
    rfl
  have hrest : ∀ j ∉ Set.range G.keep, Pointed.scalar (G.labelsMap X Y η j) = 1 := by
    intro j hj
    suffices ∀ (Z : UnitCat) F, F = (Functor.const (T.index → UnitCat)).obj Z →
        Pointed.scalar (F.map η) = 1 by
      by_cases hja : j = a
      · refine this X (G.labelsAt X Y j) ?_
        rw [Gluing.labelsAt, dif_neg (show ¬∃ k, G.keep k = j from hj), if_pos hja]
      · refine this Y (G.labelsAt X Y j) ?_
        rw [Gluing.labelsAt, dif_neg (show ¬∃ k, G.keep k = j from hj), if_neg hja]
    rintro Z _ rfl
    exact Pointed.scalar_id Z
  simp only [labelProd]
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image G.keep))
      fun j _ hj => hrest j (by simpa using hj),
    Finset.prod_image fun x _ y _ h => G.injective_keep h]
  exact Finset.prod_congr rfl fun k _ => hkeep k

/-- A morphism of labels of a disjoint union acts with the product of the two products. -/
theorem labelProd_union {S T U : ParametrizedSurface} (P : Union S T U) {l l' : S.index → UnitCat}
    {m m' : T.index → UnitCat} (η : l ⟶ l') (ξ : m ⟶ m') :
    labelProd (P.labelsMap η ξ) = labelProd η * labelProd ξ := by
  classical
  let := Fintype.ofFinite S.index
  let := Fintype.ofFinite T.index
  let := Fintype.ofFinite U.index
  simp only [labelProd]
  rw [← P.indexEquiv.symm.prod_comp, Fintype.prod_sum_type]
  congr 1 <;> refine Finset.prod_congr rfl fun i _ => ?_
  · suffices ∀ s, s = Sum.inl i → Pointed.scalar
        (Sum.rec (motive := fun s => Sum.elim l m s ⟶ Sum.elim l' m' s) η ξ s) =
          Pointed.scalar (η i) from this _ (P.indexEquiv.apply_symm_apply _)
    rintro _ rfl
    rfl
  · suffices ∀ s, s = Sum.inr i → Pointed.scalar
        (Sum.rec (motive := fun s => Sum.elim l m s ⟶ Sum.elim l' m' s) η ξ s) =
          Pointed.scalar (ξ i) from this _ (P.indexEquiv.apply_symm_apply _)
    rintro _ rfl
    rfl

/-- The product of the scalars as a functor of the labels. -/
def lineFunctor (ι : Type) [Finite ι] : (ι → UnitCat) ⥤ FGModuleCat.{0} ℂ where
  obj _ := FGModuleCat.of ℂ ℂ
  map η := FGModuleCat.ofHom (labelProd η • LinearMap.id)
  map_id l := by
    have h : labelProd (𝟙 l) = 1 := labelProd_eqToHom (rfl : l = l)
    rw [h, one_smul]
    rfl
  map_comp {l l' l''} η ξ := by
    let := Fintype.ofFinite ι
    have h : labelProd (η ≫ ξ) = labelProd η * labelProd ξ := by
      simp only [labelProd, ← Finset.prod_mul_distrib]
      rfl
    ext
    change labelProd (η ≫ ξ) • (1 : ℂ) = labelProd ξ • labelProd η • (1 : ℂ)
    rw [h, smul_smul, mul_comm]

open Classical in
/-- The product of the scalars is linear in the morphism at each circle. -/
theorem labelProd_update {ι : Type} [Finite ι] {l l' : ι → UnitCat} (η : l ⟶ l') (j : ι)
    (v : l j ⟶ l' j) :
    labelProd (Function.update η j v : l ⟶ l') =
      Pointed.scalar v * labelProd (Function.update η j (Pointed.ofScalar 1
        (Subsingleton.elim _ _)) : l ⟶ l') := by
  let := Fintype.ofFinite ι
  simp only [labelProd]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase (Finset.univ : Finset ι)
      (fun i => Pointed.scalar (Function.update η j (Pointed.ofScalar 1
        (Subsingleton.elim _ _)) i)) (Finset.mem_univ j)]
  simp only [Function.update_self]
  rw [show Pointed.scalar (Pointed.ofScalar (1 : ℂ) (Subsingleton.elim (l j).deg (l' j).deg) :
    l j ⟶ l' j) = 1 from rfl, one_mul]
  refine congrArg _ (Finset.prod_congr rfl fun i hi => ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi), Function.update_of_ne
    (Finset.ne_of_mem_erase hi)]

/-- In this category twists and braidings of letters are the scalar one. -/
theorem scalar_twistAt : ∀ (A : List UnitCat) (V : UnitCat) (B : List UnitCat),
    Pointed.scalar (twistAt unitTwist A V B) = 1
  | [], _, _ => rfl
  | _ :: A, V, B => scalar_twistAt A V B

theorem scalar_braidAt : ∀ (A : List UnitCat) (V W : UnitCat) (B : List UnitCat),
    Pointed.scalar (braidAt A V W B) = 1
  | [], _, _, _ => by
    change (1 : ℂ) * (1 * 1) = 1
    norm_num
  | _ :: A, V, W, B => scalar_braidAt A V W B

theorem scalar_contractWord : ∀ (A : List UnitCat) (X : UnitCat) (B : List UnitCat),
    Pointed.scalar (contractWord A X B) = 1
  | [], _, _ => by simp [contractWord]
  | U :: A, X, B => by
    rw [contractWord]
    refine (Pointed.scalar_comp _ _).trans ?_
    rw [Pointed.scalar_associator_hom, one_mul]
    exact scalar_contractWord A X B

theorem scalar_loopWord (V X Y : UnitCat) : Pointed.scalar (loopWord unitTwist V X Y) = 1 := by
  simp only [loopWord, loopMap, rightEval, Pointed.scalar_whiskerLeft, Pointed.scalar_comp,
    Pointed.scalar_whiskerRight, Pointed.scalar_tensorHom, Pointed.scalar_associator_hom,
    Pointed.scalar_associator_inv, Pointed.scalar_leftUnitor_hom, Pointed.scalar_leftUnitor_inv,
    Pointed.scalar_rightUnitor_hom, Pointed.scalar_rightUnitor_inv, Pointed.scalar_braiding_hom,
    Pointed.scalar_evaluation, Pointed.scalar_coevaluation]
  simp [unitBichar]
  rfl

/-- Its dimensions are one. -/
theorem ribbonScalarDim_unitCat (x : UnitCat) : ribbonScalarDim ℂ unitTwist x = 1 := by
  rw [ribbonScalarDim, Pointed.endScalar_ribbonDim]
  exact mul_one (1 : ℂ)

/-- A vector of the line as a number. -/
abbrev value {ι : Type} [Finite ι] {l : ι → UnitCat} (x : (lineFunctor ι).obj l) : ℂ := x

/-- A line is the sum over the one class of simple objects, here with factor `c`. -/
def lineGlue (c : ℂˣ) : ℂ ≃ₗ[ℂ] ⨁ _ : SimpleClass UnitCat, ℂ :=
  (LinearEquiv.smulOfUnit c).trans
    (DirectSum.lid ℂ ℂ (SimpleClass UnitCat)).symm

theorem lineGlue_apply (c : ℂˣ) (x : ℂ) (i : SimpleClass UnitCat) :
    lineGlue c x i = c * x := by
  obtain rfl : i = default := Subsingleton.elim _ _
  simp [lineGlue, DirectSum.lid, LinearEquiv.smulOfUnit, Units.smul_def]

/-- The spaces of the trivial theory, with gluings scaled by `c`, have the moves of genus zero of
the category. -/
def LineRibbonData (c : ℂˣ) : Prop :=
  HasRibbonData unitTwist (fun S => lineFunctor S.index) (fun _ _ => LinearEquiv.refl ℂ ℂ)
    (fun _ _ _ => (TensorProduct.lid ℂ ℂ).symm) (fun _ _ => lineGlue c)
    fun _ _ => (scalarEquiv _ _).symm

/-- **Example.**  They do without a factor. -/
theorem lineRibbonData_one : LineRibbonData 1 where
  twist {S n} P A V B f h _ _ _ l hs ht x := by
    refine Pointed.hom_ext ?_
    change value x = value x * _
    refine (mul_one _).symm.trans (congrArg (value x * ·) ?_)
    change (1 : ℂ) = Pointed.scalar _
    simp only [Pointed.scalar_comp, scalar_eqToHom, scalar_twistAt, mul_one]
  braiding {S T n} P Q A V W B f h _ _ _ l hs ht x := by
    refine Pointed.hom_ext ?_
    change value x = value x * _
    refine (mul_one _).symm.trans (congrArg (value x * ·) ?_)
    change (1 : ℂ) = Pointed.scalar _
    simp only [Pointed.scalar_comp, scalar_eqToHom, scalar_braidAt, mul_one]
  fusion {S S' X T n m} P P' U G Q _ _ _ _ l lS lS' i A B hl hS hS' hT u v := by
    refine Pointed.hom_ext ?_
    let : DecidableEq (SimpleClass UnitCat) := fun a b => Classical.propDecidable (a = b)
    change (lineGlue 1).symm _ = _
    refine (lineGlue 1).symm_apply_eq.2 (DFinsupp.ext fun k => ?_)
    obtain rfl : k = i := Subsingleton.elim _ _
    refine DFinsupp.single_eq_same.trans
      (Eq.trans ?_ ((lineGlue_apply 1 _ k).trans (one_mul _)).symm)
    change labelProd (eqToHom hl) * (Pointed.scalar (u ≫ eqToHom (congrArg tensorWord hS)) *
      Pointed.scalar (v ≫ eqToHom (congrArg tensorWord hS'))) = _
    simp only [Pointed.scalar_comp, scalar_eqToHom, mul_one, labelProd_eqToHom, one_mul,
      Pointed.scalar_tensorHom, scalar_contractWord, Pointed.scalar_leftUnitor_inv]

/-- **Example.**  The trivial theory: one line for every surface. -/
def lineTheory : ExtendedModularFunctor UnitCat unitTwist isRibbon_unitTwist unitSetting where
  space S := lineFunctor S.index
  space_update_add S {l l'} η j f g x := by
    classical
    change labelProd (Function.update η j (f + g) : l ⟶ l') * value x =
      labelProd (Function.update η j f : l ⟶ l') * value x +
        labelProd (Function.update η j g : l ⟶ l') * value x
    rw [labelProd_update η j (f + g), labelProd_update η j f, labelProd_update η j g]
    change (Pointed.scalar f + Pointed.scalar g) * _ * _ = _
    ring
  space_update_smul S {l l'} η j z f x := by
    classical
    change labelProd (Function.update η j (z • f) : l ⟶ l') * value x =
      z * (labelProd (Function.update η j f : l ⟶ l') * value x)
    rw [labelProd_update η j (z • f), labelProd_update η j f]
    change z * Pointed.scalar f * _ * _ = _
    ring
  anomaly := 1
  map_addWeight _ _ x := (one_smul ℂ x).symm
  map _ _ := LinearEquiv.refl ℂ ℂ
  map_natural {S T} f {l l'} η x := by
    change labelProd (fun i => η (f.perm i)) * (value x) = labelProd η * (value x)
    rw [labelProd_comp_equiv f.perm η]
  map_id _ _ _ := rfl
  map_comp _ _ _ _ := rfl
  emptyIso _ _ _ := LinearEquiv.refl ℂ ℂ
  emptyIso_map {E F} _ _ f _ {l l'} η x := by
    change labelProd η * (value x) = x
    have : IsEmpty F.index := ⟨fun i => IsEmpty.false (F.disc i 0)⟩
    let := Fintype.ofFinite F.index
    have h : labelProd η = 1 := by simp [labelProd]
    rw [h, one_mul]
  unionIso _ _ _ := (TensorProduct.lid ℂ ℂ).symm
  unionIso_natural {S T X} P {l l' m m'} η ξ x := by
    change (1 : ℂ) ⊗ₜ[ℂ] (labelProd (P.labelsMap η ξ) * value x) =
      (labelProd η • (1 : ℂ)) ⊗ₜ[ℂ] (labelProd ξ * value x)
    rw [labelProd_union, TensorProduct.smul_tmul, smul_eq_mul, mul_assoc]
  unionIso_map {S T X S' T' X'} P P' f g k hf hg hk _ _ _ _ _ _ l m hl x := by
    change (1 : ℂ) ⊗ₜ[ℂ] (labelProd (eqToHom hl) * (value x)) = (1 : ℂ) ⊗ₜ[ℂ] (value x)
    rw [labelProd_eqToHom, one_mul]
  unionIso_assoc {A B D X Y Z} PX PXD PY PAY _ _ l m n hl x := by
    change (TensorProduct.assoc ℂ ℂ ℂ ℂ) (((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) ⊗ₜ[ℂ] (value x)) =
      (1 : ℂ) ⊗ₜ[ℂ] ((1 : ℂ) ⊗ₜ[ℂ] (labelProd (eqToHom hl) * (value x)))
    rw [labelProd_eqToHom, one_mul]
    rfl
  unionIso_comm {S T X} P P' _ _ l m hl x := by
    change (1 : ℂ) ⊗ₜ[ℂ] (labelProd (eqToHom hl) * (value x)) = (value x) ⊗ₜ[ℂ] (1 : ℂ)
    rw [labelProd_eqToHom, one_mul]
    calc (1 : ℂ) ⊗ₜ[ℂ] (value x) = (1 : ℂ) ⊗ₜ[ℂ] ((value x) • (1 : ℂ)) := by simp
      _ = ((value x) • (1 : ℂ)) ⊗ₜ[ℂ] (1 : ℂ) := (TensorProduct.smul_tmul _ _ _).symm
      _ = _ := by simp
  unionIso_empty {S E} _ P _ _ l m hl x := by
    change (1 : ℂ) ⊗ₜ[ℂ] (labelProd (eqToHom hl) * (value x)) = (value x) ⊗ₜ[ℂ] (1 : ℂ)
    rw [labelProd_eqToHom, one_mul]
    calc (1 : ℂ) ⊗ₜ[ℂ] (value x) = (1 : ℂ) ⊗ₜ[ℂ] ((value x) • (1 : ℂ)) := by simp
      _ = ((value x) • (1 : ℂ)) ⊗ₜ[ℂ] (1 : ℂ) := (TensorProduct.smul_tmul _ _ _).symm
      _ = _ := by simp
  glueIso _ _ := lineGlue 1
  glueIso_natural {S T a b} G {l l'} η x i := by
    change lineGlue 1 (labelProd η * (value x)) i =
      labelProd (G.labelsMap i.out (i.out)ᘁ η) * lineGlue 1 (value x) i
    rw [lineGlue_apply, lineGlue_apply, labelProd_labelsMap]
    ring
  glueIso_map {S T S' T' a b a' b'} G G' f g _ _ _ _ _ _ _ _ _ l i hl x := by
    change lineGlue 1 (value x) i = labelProd (eqToHom hl) * lineGlue 1 (value x) i
    rw [labelProd_eqToHom, one_mul]
  glueIso_swap {S T a b} G G' _ _ l i j s t hst η ha ha' hb hb' hk hηa hηb hηk x := by
    change lineGlue 1 (value x) j = labelProd η * lineGlue 1 (value x) i
    rw [lineGlue_apply, lineGlue_apply]
    suffices h : labelProd η = 1 by rw [h, one_mul]
    classical
    let := Fintype.ofFinite S.index
    have hst' := congrArg Pointed.scalar hst
    change Pointed.scalar s.hom * Pointed.scalar t.hom * (1 * (1 * 1)) = (1 : ℂ) at hst'
    simp only [mul_one] at hst'
    have h1 : ∀ k ∈ (Finset.univ : Finset S.index), k ∉ ({a, b} : Finset S.index) →
        Pointed.scalar (η k) = 1 := by
      intro k _ hk'
      obtain ⟨k', rfl⟩ : k ∈ Set.range G.keep := by
        rw [G.range_keep]
        simpa using hk'
      rw [hηk k', scalar_eqToHom]
    simp only [labelProd]
    rw [← Finset.prod_subset (Finset.subset_univ _) h1, Finset.prod_pair G.ne, hηa, hηb]
    simp only [Pointed.scalar_comp, scalar_eqToHom, one_mul, mul_one]
    rw [mul_comm]
    exact hst'
  glueIso_comm {S S₁ S₂ T a b c' d c₁ d₁ a₂ b₂} G₁ G₁₂ G₂ G₂₁ _ _ _ _ _ _ l i j hl x := by
    change labelProd (eqToHom hl) * lineGlue 1 (lineGlue 1 (value x) j) i =
      lineGlue 1 (lineGlue 1 (value x) i) j
    rw [labelProd_eqToHom, one_mul, lineGlue_apply, lineGlue_apply, lineGlue_apply, lineGlue_apply]
  glueIso_union {S S' T X X' a b} G P P' G' _ _ l m i hl x := by
    change (1 : ℂ) ⊗ₜ[ℂ] (labelProd (eqToHom hl) * lineGlue 1 (value x) i) =
      (lineGlue 1 (1 : ℂ) i) ⊗ₜ[ℂ] (value x)
    rw [labelProd_eqToHom, one_mul, lineGlue_apply, lineGlue_apply, Units.val_one, one_mul, one_mul]
  sphereIso _ l := (scalarEquiv _ _).symm
  sphereIso_natural {S n} P {l l'} η x := by
    refine Pointed.hom_ext ?_
    change labelProd η * (value x) =
      (value x) * Pointed.scalar (tensorWordMap fun k => η (P.order k))
    rw [scalar_tensorWordMap, mul_comm]
    congr 1
    let := Fintype.ofFinite S.index
    simp only [labelProd]
    exact (Equiv.prod_comp P.order fun k => Pointed.scalar (η k)).symm
  sphereIso_map {S S' n} P P' f h _ _ _ _ l hl x := by
    refine Pointed.hom_ext ?_
    change value x = value x * Pointed.scalar (eqToHom (congrArg tensorWord hl))
    rw [scalar_eqToHom, mul_one]
  ribbonData := lineRibbonData_one

/-- **Example.**  It has modular data for `r = 1`. -/
theorem lineTheory_hasModularData : lineTheory.HasModularData 1 where
  ne_zero := one_ne_zero
  sq_eq := by rw [finsum_unique, ribbonScalarDim_unitCat]
  twist := lineRibbonData_one.twist
  braiding := lineRibbonData_one.braiding
  fusion := lineRibbonData_one.fusion
  sMove {S T} P G ta tb _ _ f _ _ l V i j hs ht u := by
    refine Pointed.hom_ext ?_
    change lineGlue 1 ((lineGlue 1).symm _) j = _
    refine (congrArg (fun y => y j) ((lineGlue 1).apply_symm_apply _)).trans ?_
    obtain rfl : j = i := Subsingleton.elim _ _
    let : DecidableEq (SimpleClass UnitCat) := fun a b => Classical.propDecidable (a = b)
    refine DFinsupp.single_eq_same.trans ?_
    change Pointed.scalar (u ≫ eqToHom (congrArg tensorWord hs)) =
      (ribbonScalarDim ℂ unitTwist j.out / 1) * _
    simp only [Pointed.scalar_comp, scalar_eqToHom, scalar_loopWord, ribbonScalarDim_unitCat,
      div_one, one_mul, mul_one]

/-- So the category with one simple object has an extended modular functor. -/
theorem nonempty_unitCat :
    Nonempty (ExtendedModularFunctor UnitCat unitTwist isRibbon_unitTwist unitSetting) :=
  ⟨lineTheory⟩

/-- **Value.**  The trivial theory has central charge zero: a weight does not act. -/
theorem lineTheory_map_weight {S T : ParametrizedSurface} (f : Morphism S T) (n : ℤ)
    (l : T.index → UnitCat) (x : (lineTheory.space S).obj fun i => l (f.perm i)) :
    lineTheory.map { f with weight := f.weight + n } l x = lineTheory.map f l x :=
  rfl

/-- **Non-example.**  No functor has modular data for `r = 0`, even where every S-move is empty:
the S-matrix is never divided by zero. -/
theorem not_hasModularData_zero {C : Type} [Category.{0} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
    {hθ : IsRibbon θ} {hC : IsSemisimple C ∧ Finite (SimpleClass C)}
    (τ : ExtendedModularFunctor C θ hθ hC) : ¬ τ.HasModularData 0 := fun H =>
  H.ne_zero rfl

/-- **Non-example.**  Over a category without simple objects no functor has modular data: the
square of `r` would be an empty sum. -/
theorem nonempty_simpleClass_of_hasModularData {τ : ExtendedModularFunctor C θ hθ hC} {r : ℂ}
    (H : τ.HasModularData r) : Nonempty (SimpleClass C) := by
  by_contra h
  rw [not_nonempty_iff] at h
  exact pow_ne_zero 2 H.ne_zero (H.sq_eq.trans (finsum_of_isEmpty _))

end Trivial

section Fusion

/-- An affine map of the plane with nonzero factor preserves orientation. -/
theorem isOrientationPreservingAt_mul {a : ℂ} (ha : a ≠ 0) (w : ℂ) :
    IsOrientationPreservingAt (fun z => a * z) w := by
  refine isOrientationPreservingAt_of_hasFDerivAt (L := ContinuousLinearMap.mul ℝ ℂ a)
    (ContinuousLinearMap.mul ℝ ℂ a).hasFDerivAt
    (Filter.Eventually.of_forall fun z => by fun_prop) ?_
  show 0 < LinearMap.det (ContinuousLinearMap.mul ℝ ℂ a : ℂ →ₗ[ℝ] ℂ)
  rw [show (ContinuousLinearMap.mul ℝ ℂ a : ℂ →ₗ[ℝ] ℂ) = Algebra.lmul ℝ ℂ a from rfl,
    ← Algebra.norm_apply, Algebra.norm_complex_apply]
  exact Complex.normSq_pos.2 ha

/-- The coordinate `a z` on the sphere. -/
def scaledModel (a : ℂ) (ha : a ≠ 0) : OnePoint ℂ ≃ₜ (ClosedOrientedManifold.sphere 2).carrier :=
  (Homeomorph.mulLeft₀ a ha).onePointCongr.trans StereoSphere.model

theorem scaledModel_coe (a : ℂ) (ha : a ≠ 0) (z : ℂ) :
    scaledModel a ha (z : OnePoint ℂ) = StereoSphere.model ((a * z : ℂ) : OnePoint ℂ) := by
  simp [scaledModel]

theorem preserves_scaledModel (a : ℂ) (ha : a ≠ 0) (z : ℂ) :
    Surface.PreservesOrientationAt (ClosedOrientedManifold.sphere 2).orientation
      (fun w : ℂ => scaledModel a ha (w : OnePoint ℂ)) z := by
  refine ((preservesOrientationAt_model (a * z)).comp_right
    (isOrientationPreservingAt_mul ha z)).congr (Filter.Eventually.of_forall fun w => ?_)
  exact (scaledModel_coe a ha w).symm

/-- A disc is the standard sphere with one hole, with doubled coordinate. -/
def standardDisc : StandardSphere discOne 1 where
  order := finOneEquiv
  model := scaledModel 2 two_ne_zero
  preserves := preserves_scaledModel 2 two_ne_zero
  disc_eq k w _ := by
    refine Eq.trans ?_ (scaledModel_coe 2 two_ne_zero _).symm
    fin_cases k
    change StereoSphere.model (w : OnePoint ℂ) = _
    simp
    ring

/-- The sphere without holes with the opposite coordinate. -/
def standardNeg : StandardSphere (holes 0) 0 where
  order := _root_.Equiv.refl (Fin 0)
  model := scaledModel (-1) (neg_ne_zero.2 one_ne_zero)
  preserves := preserves_scaledModel _ _
  disc_eq k := k.elim0

/-- The two discs glued with the second circle named first. -/
def glueDiscsFlip : Gluing two (.inr ()) (.inl ()) (holes 0) where
  ne := glueDiscs.ne.symm
  keep := glueDiscs.keep
  injective_keep := glueDiscs.injective_keep
  range_keep := by rw [glueDiscs.range_keep, Set.pair_comm]
  toFun := glueDiscs.toFun
  continuousOn_toFun := glueDiscs.continuousOn_toFun
  image_body := glueDiscs.image_body
  toFun_eq_iff x hx y hy := by
    have h : ∀ p q, two.Seam (.inl ()) (.inr ()) p q ↔ two.Seam (.inr ()) (.inl ()) q p := by
      refine fun p q => ⟨?_, ?_⟩ <;>
      · rintro ⟨w, hw, hp, hq⟩
        exact ⟨-starRingEnd ℂ w, by simpa using hw, hq, by simpa using hp⟩
    rw [glueDiscs.toFun_eq_iff x hx y hy, h, h, or_comm (a := two.Seam _ _ y x)]
  toFun_disc := glueDiscs.toFun_disc
  preserves := glueDiscs.preserves
  collapse := ContinuousMap.comp
    ⟨Quot.map id fun _ _ h => ⟨Set.union_comm _ _ ▸ h.1, Set.union_comm _ _ ▸ h.2⟩,
      continuous_quot_lift _ continuous_quot_mk⟩ glueDiscs.collapse
  collapse_toFun x hx := by
    rw [ContinuousMap.comp_apply, glueDiscs.collapse_toFun x hx]
    rfl
  collapse_disc j := j.elim0
  lagrangian_eq := by
    have : Subsingleton (singularCohomologyB ℝ (holes 0).surface.carrier ℝ 1) :=
      subsingleton_singularCohomology_one_sphere ℝ ℝ le_rfl
    exact Subsingleton.elim _ _

/-- The two discs map a half plane `K` through `0` to a half plane of the sphere. -/
theorem glueDiscsFlip_image {K : Set ℂ} (h0 : (0 : ℂ) ∈ K) (h2 : ∀ z ∈ K, 2 * z ∈ K)
    (hinv : ∀ z ∈ K, -(2 * z)⁻¹ ∈ K) :
    glueDiscsFlip.toFun '' ((union discOne discOne).homeo ⁻¹'
        (Sum.inl '' (standardDisc.model '' insert OnePoint.infty ((↑) '' K)) ∪
          Sum.inr '' (standardDisc.model '' insert OnePoint.infty ((↑) '' K))) ∩ two.body) ⊆
      standardNeg.model '' insert OnePoint.infty ((↑) '' K) := by
  rintro _ ⟨x, ⟨hx, -⟩, rfl⟩
  have hm : ∀ z : ℂ,
      standardNeg.model (z : OnePoint ℂ) = StereoSphere.model ((-z : ℂ) : OnePoint ℂ) := fun z =>
    (scaledModel_coe _ _ z).trans (by simp)
  have hinf : standardNeg.model OnePoint.infty = StereoSphere.model OnePoint.infty := rfl
  have hd : standardDisc.model OnePoint.infty = StereoSphere.model OnePoint.infty := rfl
  rcases hx with ⟨p, ⟨y, hy, rfl⟩, hx⟩ | ⟨p, ⟨y, hy, rfl⟩, hx⟩
  · obtain rfl : x = Sum.inl (standardDisc.model y) := hx.symm
    change invert (standardDisc.model y) ∈ _
    rcases hy with rfl | ⟨z, hz, rfl⟩
    · refine ⟨((0 : ℂ) : OnePoint ℂ), Or.inr ⟨0, h0, rfl⟩, ?_⟩
      rw [hm, neg_zero, hd]
      exact invert_model_infty.symm
    · rw [show standardDisc.model (z : OnePoint ℂ) = _ from scaledModel_coe _ _ z]
      by_cases hz0 : z = 0
      · refine ⟨OnePoint.infty, Or.inl rfl, ?_⟩
        rw [hz0, mul_zero, hinf]
        exact invert_model_zero.symm
      · refine ⟨_, Or.inr ⟨_, hinv z hz, rfl⟩, ?_⟩
        rw [hm, neg_neg]
        exact (invert_model (mul_ne_zero two_ne_zero hz0)).symm
  · obtain rfl : x = Sum.inr (standardDisc.model y) := hx.symm
    change negate (standardDisc.model y) ∈ _
    rcases hy with rfl | ⟨z, hz, rfl⟩
    · refine ⟨OnePoint.infty, Or.inl rfl, ?_⟩
      rw [hinf, hd]
      exact negate_model_infty.symm
    · rw [show standardDisc.model (z : OnePoint ℂ) = _ from scaledModel_coe _ _ z]
      refine ⟨_, Or.inr ⟨_, h2 z hz, rfl⟩, ?_⟩
      rw [hm]
      exact (negate_model _).symm

/-- The lower halves of the discs go to the lower half, the upper ones to the upper half. -/
theorem glueDiscsFlip_halves :
    glueDiscsFlip.toFun '' ((union discOne discOne).homeo ⁻¹'
        (Sum.inl '' standardDisc.lower ∪ Sum.inr '' standardDisc.lower) ∩ two.body) ⊆
          standardNeg.lower ∧
      glueDiscsFlip.toFun '' ((union discOne discOne).homeo ⁻¹'
        (Sum.inl '' standardDisc.upper ∪ Sum.inr '' standardDisc.upper) ∩ two.body) ⊆
          standardNeg.upper :=
  ⟨glueDiscsFlip_image (K := {z | z.im ≤ 0}) (by simp)
      (fun z (hz : z.im ≤ 0) => show (2 * z).im ≤ 0 by simp; linarith)
      fun z (hz : z.im ≤ 0) => show (-(2 * z)⁻¹).im ≤ 0 by
        rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
        exact div_nonpos_of_nonpos_of_nonneg (by simp; linarith) (Complex.normSq_nonneg _),
    glueDiscsFlip_image (K := {z | 0 ≤ z.im}) (by simp)
      (fun z (hz : 0 ≤ z.im) => show 0 ≤ (2 * z).im by simp; linarith)
      fun z (hz : 0 ≤ z.im) => show 0 ≤ (-(2 * z)⁻¹).im by
        rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
        exact div_nonneg (by simp; linarith) (Complex.normSq_nonneg _)⟩

/-- **Non-example.**  With gluings scaled by `c` the fusion move fails unless `c = 1`: the two discs
glue to the sphere. -/
theorem lineRibbonData_iff (c : ℂˣ) : LineRibbonData c ↔ c = 1 := by
  refine ⟨fun H => ?_, fun h => h ▸ lineRibbonData_one⟩
  let : DecidableEq (SimpleClass UnitCat) := fun a b => Classical.propDecidable (a = b)
  let i : SimpleClass UnitCat := default
  let l : (holes 0).index → UnitCat := fun k => k.elim0
  have h := H.fusion standardDisc standardDisc (union discOne discOne) glueDiscsFlip standardNeg
    glueDiscsFlip_halves.1 glueDiscsFlip_halves.2 (fun k => k.elim0) (fun k => k.elim0) l
    (fun _ => (i.out)ᘁ) (fun _ => i.out) i [] []
    (funext fun _ => congrArg Pointed.mk (Subsingleton.elim _ _)) rfl rfl rfl
    ((scalarEquiv _ _).symm 1) ((scalarEquiv _ _).symm 1)
  have h' := congrArg Pointed.scalar h
  simp only [Pointed.scalar_comp, scalar_eqToHom, Pointed.scalar_tensorHom, scalar_contractWord,
    Pointed.scalar_leftUnitor_inv] at h'
  change (lineGlue c).symm _ = _ at h'
  have h'' := congrArg (fun y => y i) ((lineGlue c).symm_apply_eq.1 h')
  replace h'' := (DFinsupp.single_eq_same.symm.trans h'').trans (lineGlue_apply _ _ _)
  change labelProd _ * (Pointed.scalar ((scalarEquiv _ _).symm (1 : ℂ) ≫ _) *
    Pointed.scalar ((scalarEquiv _ _).symm (1 : ℂ) ≫ _)) = _ at h''
  simp only [labelProd_eqToHom, Pointed.scalar_comp, scalar_eqToHom] at h''
  have e : ∀ x y : UnitCat, Pointed.scalar ((scalarEquiv x y).symm 1) = 1 := fun _ _ => rfl
  simp only [e, mul_one] at h''
  exact Units.ext h''.symm

end Fusion

section Moves

/-- **The moves of genus zero determine the twist**: the spaces of a functor are ribbon data for no
other one. -/
theorem twist_eq_of_hasRibbonData {θ' : 𝟭 C ≅ 𝟭 C} (τ : ExtendedModularFunctor C θ hθ hC)
    (H : HasRibbonData θ' τ.space τ.map τ.unionIso τ.glueIso τ.sphereIso) : θ' = θ :=
  FurtherTheory.ExtendedModularFunctor.twist_eq_of_hasRibbonData τ H

open Classical in
/-- The sign `-1` for a morphism which permutes the circles of a surface. -/
def permSign {S T : ParametrizedSurface} (f : Morphism S T) : ℂˣ :=
  if HEq f.perm (_root_.Equiv.refl S.index) then 1 else -1

/-- **Non-example.**  If in the trivial theory the morphisms which permute circles change the sign,
half twists no longer act by the braiding. -/
theorem not_hasRibbonData_permSign :
    ¬ HasRibbonData unitTwist (fun S => lineFunctor S.index)
      (fun f _ => LinearEquiv.smulOfUnit (permSign f)) (fun _ _ _ => (TensorProduct.lid ℂ ℂ).symm)
      (fun _ _ => lineGlue 1) fun _ _ => (scalarEquiv _ _).symm := fun H => by
  have h := congrArg Pointed.scalar (H.braiding (standard 2) (standard 2) [] (𝟙_ UnitCat)
    (𝟙_ UnitCat) [] ParametrizedSurfaceSanity.braid halfTwistMap braid_spec.1 rfl
    isHalfTwistAt_halfTwistMap (fun _ => 𝟙_ UnitCat) rfl rfl (1 : ℂ))
  have hs : permSign ParametrizedSurfaceSanity.braid = -1 := if_neg fun h =>
    absurd (congrArg (fun e : Fin 2 ≃ Fin 2 => e 0) (eq_of_heq h)) (show (1 : Fin 2) ≠ 0 by decide)
  rw [hs] at h
  change ((-1 : ℂˣ) : ℂ) * (1 : ℂ) = (1 : ℂ) * Pointed.scalar _ at h
  simp only [Pointed.scalar_comp, scalar_eqToHom, scalar_braidAt] at h
  norm_num at h

end Moves

section Omega

/-- The bicharacter `ω ^ (x y)` on `ℤ/3`. -/
abbrev omegaBichar : Bicharacter (ZMod 3) ℂ :=
  Bicharacter.ofRootOfUnity 3 Pointed.omega Pointed.omega_pow_three

/-- The category of its three invertible objects. -/
abbrev OmegaCat : Type :=
  Pointed omegaBichar

/-- Its twist: `θ_x = ω ^ (x²)`. -/
abbrev omegaTwist : 𝟭 OmegaCat ≅ 𝟭 OmegaCat :=
  Pointed.quadraticTwist omegaBichar

/-- The cube root of unity is not real. -/
theorem omega_ne_inv : ((Pointed.omega : ℂˣ) : ℂ) ≠ ((Pointed.omega⁻¹ : ℂˣ) : ℂ) := by
  intro h
  have h' : (Pointed.omega : ℂˣ) = Pointed.omega⁻¹ := Units.ext h
  have h1 : Pointed.omega ^ 2 = 1 := by rw [sq]; exact mul_eq_one_iff_eq_inv.2 h'
  have h2 : Pointed.omega = 1 := by
    have h3 := Pointed.omega_pow_three
    rwa [pow_succ, h1, one_mul] at h3
  have h4 := congrArg (fun u : ℂˣ => (u : ℂ).im) h2
  simp [Pointed.omega_coe] at h4

/-- A strand `x` linked once by a strand `y` is the double braiding. -/
theorem scalar_loopMap_omega (x y : ZMod 3) :
    Pointed.scalar (loopMap omegaTwist (⟨x⟩ : OmegaCat) ⟨y⟩) =
      (omegaBichar.toFun x y * omegaBichar.toFun y x : ℂˣ) := by
  rw [loopMap, rightEval]
  simp only [Pointed.scalar_comp, Pointed.scalar_whiskerLeft,
    Pointed.scalar_whiskerRight, Pointed.scalar_tensorHom, Pointed.scalar_associator_hom,
    Pointed.scalar_associator_inv, Pointed.scalar_leftUnitor_hom, Pointed.scalar_leftUnitor_inv,
    Pointed.scalar_coevaluation, Pointed.scalar_evaluation, Pointed.scalar_braiding_hom,
    Pointed.deg_rightDual]
  rw [show Pointed.scalar (omegaTwist.hom.app (⟨x⟩ : OmegaCat)) = omegaBichar.toFun x x from rfl]
  simp only [Bicharacter.neg_left, Bicharacter.neg_right, inv_inv, Units.val_mul]
  simp

/-- So times the dimension it is the entry of the S-matrix, with no inverse and no conjugate. -/
theorem dim_mul_loop_eq_sMatrix_omega (a c : SimpleClass OmegaCat) :
    ribbonScalarDim ℂ omegaTwist c.out * Pointed.scalar (loopMap omegaTwist a.out c.out) =
      sMatrix ℂ omegaTwist a c := by
  rw [show a.out = (⟨Pointed.simpleClassEquiv a⟩ : OmegaCat) from
      congrArg Pointed.mk (Pointed.deg_out a),
    show c.out = (⟨Pointed.simpleClassEquiv c⟩ : OmegaCat) from
      congrArg Pointed.mk (Pointed.deg_out c),
    scalar_loopMap_omega, Pointed.ribbonScalarDim_quadraticTwist, one_mul,
    ← show Pointed.autOfUnits (b := omegaBichar) omegaBichar.quadratic = omegaTwist from rfl,
    Pointed.sMatrix_autOfUnits]
  simp only [Bicharacter.quadratic, Units.val_mul, Bicharacter.neg_right, mul_assoc,
    Units.mul_inv, mul_one]

variable {hθ : IsRibbon omegaTwist} {hC : IsSemisimple OmegaCat ∧ Finite (SimpleClass OmegaCat)}
  (τ : ExtendedModularFunctor OmegaCat omegaTwist hθ hC)

/-- The labels `x`, `-x` of the sphere with two holes. -/
abbrev dualPair (x : ZMod 3) : Fin 2 → OmegaCat :=
  ![⟨x⟩, ⟨-x⟩]

/-- With labels `x`, `-x` the sphere with two holes has a line. -/
theorem finrank_dualPair (x : ZMod 3) :
    Module.finrank ℂ ((τ.space (holes 2)).obj (dualPair x)) = 1 := by
  rw [(τ.sphereIso (standard 2) _).finrank_eq]
  refine (LinearEquiv.finrank_eq (N := ℂ) ?_).trans (Module.finrank_self ℂ)
  refine
    { toFun := Pointed.scalar
      invFun := fun c => Pointed.ofScalar c ?_
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => Pointed.hom_ext rfl
      right_inv := fun _ => rfl }
  change (0 : ZMod 3) = (dualPair x 0).deg + ((dualPair x 1).deg + 0)
  simp [dualPair]

/-- Scalars of sphere vectors are the vectors. -/
theorem smul_of_scalar {l : Fin 2 → OmegaCat} {v w : (τ.space (holes 2)).obj l} {c : ℂ}
    (h : Pointed.scalar (τ.sphereIso (standard 2) l w) =
      c * Pointed.scalar (τ.sphereIso (standard 2) l v)) : w = c • v := by
  apply (τ.sphereIso (standard 2) l).injective
  rw [map_smul]
  exact Pointed.hom_ext h

/-- The scalar of a morphism from an equality of objects. -/
theorem scalar_eqToHom_omega {a c : OmegaCat} (h : a = c) : Pointed.scalar (eqToHom h) = 1 := by
  subst h
  exact Pointed.scalar_id a

/-- The scalar of a composite with two morphisms from equalities. -/
theorem scalar_between {a c d e g : OmegaCat} (p : a ⟶ c) (hcd : c = d) (q : d ⟶ e) (heg : e = g) :
    Pointed.scalar (p ≫ eqToHom hcd ≫ q ≫ eqToHom heg) = Pointed.scalar q * Pointed.scalar p := by
  subst hcd heg
  simp [mul_comm]

/-- The scalar of a composite ending in a morphism from an equality. -/
theorem scalar_after {a c e g : OmegaCat} (p : a ⟶ c) (q : c ⟶ e) (heg : e = g) :
    Pointed.scalar (p ≫ q ≫ eqToHom heg) = Pointed.scalar q * Pointed.scalar p := by
  subst heg
  simp [mul_comm]

/-- The loop on words is the loop. -/
theorem scalar_loopWord_omega (V X Y : OmegaCat) :
    Pointed.scalar (loopWord omegaTwist V X Y) = Pointed.scalar (loopMap omegaTwist X Y) := by
  refine (Pointed.scalar_comp (X ◁ (ρ_ Xᘁ).hom) (loopMap omegaTwist X Y ≫ Y ◁ (ρ_ Yᘁ).inv)).trans
    ((congrArg₂ (· * ·) (Pointed.scalar_rightUnitor_hom Xᘁ)
      (Pointed.scalar_comp _ (Y ◁ (ρ_ Yᘁ).inv))).trans ?_)
  refine (one_mul _).trans ((congrArg₂ (· * ·) rfl (Pointed.scalar_rightUnitor_inv Yᘁ)).trans ?_)
  exact mul_one _

/-- The Dehn twist about the hole labelled `2 = -1` multiplies by `ω`, not by `ω⁻¹`. -/
theorem map_dehn_omega (v : (τ.space (holes 2)).obj (dualPair 1)) :
    τ.map dehn (dualPair 1) v = (Pointed.omega : ℂ) • v := by
  refine smul_of_scalar τ ?_
  have h := congrArg Pointed.scalar (map_dehn τ (dualPair 1) rfl v)
  refine h.trans ((scalar_between _ _ _ _).trans (congrArg (· * _) ?_))
  exact congrArg Units.val
    (Bicharacter.ofRootOfUnity_three_quadratic _ Pointed.omega_pow_three).2.2

/-- It is not the inverse: the line is non-zero and `ω` is not real. -/
theorem map_dehn_omega_ne :
    ∃ v : (τ.space (holes 2)).obj (dualPair 1),
      τ.map dehn (dualPair 1) v ≠ ((Pointed.omega⁻¹ : ℂˣ) : ℂ) • v := by
  have : Nontrivial ((τ.space (holes 2)).obj (dualPair 1)) :=
    Module.nontrivial_of_finrank_eq_succ (finrank_dualPair τ 1)
  obtain ⟨v, hv⟩ := exists_ne (0 : (τ.space (holes 2)).obj (dualPair 1))
  refine ⟨v, fun h => ?_⟩
  rw [map_dehn_omega τ v] at h
  exact omega_ne_inv (smul_left_injective ℂ hv h)

/-- The half twist of holes labelled `1`, `2` has scalar `ω ^ (2 · 1)`, the braiding, not its
inverse `ω`. -/
theorem map_braid_omega
    (x : (τ.space (holes 2)).obj fun i => dualPair 1 (ParametrizedSurfaceSanity.braid.perm i)) :
    Pointed.scalar (τ.sphereIso (standard 2) (dualPair 1)
        (τ.map ParametrizedSurfaceSanity.braid (dualPair 1) x)) =
      ((Pointed.omega⁻¹ : ℂˣ) : ℂ) * Pointed.scalar (τ.sphereIso (standard 2) _ x) := by
  have h := congrArg Pointed.scalar (map_braid τ (dualPair 1) rfl rfl x)
  refine h.trans ((scalar_between _ _ _ _).trans (congrArg (· * _) ?_))
  rw [show (Pointed.omega⁻¹ : ℂˣ) = omegaBichar.toFun (dualPair 1 1).deg (dualPair 1 0).deg from
    (eq_inv_of_mul_eq_one_left (by
      rw [show omegaBichar.toFun (dualPair 1 1).deg (dualPair 1 0).deg = Pointed.omega ^ 2 from rfl,
        ← pow_succ]
      exact Pointed.omega_pow_three)).symm]
  refine (Pointed.scalar_comp _ _).trans ((congrArg₂ (· * ·) (Pointed.scalar_associator_inv _ _ _)
    (Pointed.scalar_comp _ _)).trans ?_)
  refine (one_mul _).trans ((congrArg₂ (· * ·) rfl (Pointed.scalar_associator_hom _ _ _)).trans ?_)
  exact mul_one _

/-- **Non-example.**  The spaces of a functor are not ribbon data for the inverse braiding. -/
theorem not_hasRibbonData_reverse_omega (θ' : 𝟭 OmegaCat ≅ 𝟭 OmegaCat) :
    ¬ @HasRibbonData OmegaCat _ _ _ _ (reverseBraiding OmegaCat) _ θ' τ.space τ.map τ.unionIso
      τ.glueIso τ.sphereIso := fun H => by
  have h := congrArg Pointed.scalar
    (FurtherTheory.ExtendedModularFunctor.symmetric_of_hasRibbonData_reverse τ H ⟨1⟩ ⟨1⟩)
  simp only [Pointed.scalar_comp, Pointed.scalar_braiding_hom, Pointed.scalar_id] at h
  rw [show omegaBichar.toFun 1 1 = Pointed.omega from pow_one _] at h
  exact omega_ne_inv (congrArg Units.val (mul_eq_one_iff_eq_inv.1 (Units.ext h)))

/-- On the torus the S-move from the summand of `i` to that of `j` is the entry of the S-matrix
divided by `r`, for the unit on the hole. -/
theorem sMove_omega {r : ℂ} (H : τ.HasModularData r) {S T : ParametrizedSurface}
    (P : StandardSphere S 3) (G : Gluing S (P.order 1) (P.order 2) T)
    (ta tb : T.surface.carrier ≃ₜ T.surface.carrier)
    (hta : T.IsTwistAlong (G.toFun '' (S.disc (P.order 1) '' Metric.sphere 0 1)) ta)
    (htb : T.IsTwistAlong (G.toFun '' (P.model '' ((fun z : ℂ => (z : OnePoint ℂ)) ''
      segment ℝ (5 / 2) (7 / 2)))) tb)
    (f : Morphism T T) (hf : f.IsRepresentedBy ((ta.trans tb).trans ta)) (hw : f.weight = 0)
    (l : T.index → OmegaCat) (i j : SimpleClass OmegaCat)
    (hs : [𝟙_ OmegaCat, i.out, (i.out)ᘁ] = List.ofFn fun k =>
      G.labels i.out (i.out)ᘁ (fun c => l (f.perm c)) (P.order k))
    (ht : [𝟙_ OmegaCat, j.out, (j.out)ᘁ] = List.ofFn fun k =>
      G.labels j.out (j.out)ᘁ l (P.order k))
    (u : 𝟙_ OmegaCat ⟶ tensorWord [𝟙_ OmegaCat, i.out, (i.out)ᘁ]) :
    letI : DecidableEq (SimpleClass OmegaCat) := fun a c => Classical.propDecidable (a = c)
    Pointed.scalar (τ.sphereIso P _ (τ.glueIso G l (τ.map f l ((τ.glueIso G _).symm
        (DirectSum.lof ℂ _
          (fun i => (τ.space S).obj (G.labels i.out (i.out)ᘁ fun c => l (f.perm c))) i
          ((τ.sphereIso P _).symm (u ≫ eqToHom (congrArg tensorWord hs)))))) j)) =
      sMatrix ℂ omegaTwist i j / r * Pointed.scalar u := by
  refine (congrArg Pointed.scalar
    (H.sMove P G ta tb hta htb f hf hw l (𝟙_ OmegaCat) i j hs ht u)).trans ?_
  rw [← dim_mul_loop_eq_sMatrix_omega]
  refine (congrArg (ribbonScalarDim ℂ omegaTwist j.out / r * ·) (scalar_after u
    (loopWord omegaTwist (𝟙_ OmegaCat) i.out j.out) _)).trans ?_
  rw [scalar_loopWord_omega]
  ring

end Omega

section UnequalDimensions

/-- The pairing `(-1) ^ (x₁ y₂)` of signs on `(ℤ/2)²`. -/
def toricSign (x y : ZMod 2 × ZMod 2) : ℤˣ :=
  (-1) ^ (x.1.val * y.2.val)

/-- The bicharacter of this pairing. -/
abbrev toricBichar : Bicharacter (ZMod 2 × ZMod 2) ℂ :=
  Bicharacter.ofSign ℂ toricSign (by decide) (by decide)

/-- The category of its four invertible objects. -/
abbrev ToricCat : Type :=
  Pointed toricBichar

/-- The quadratic form times the sign `(-1) ^ x₁`. -/
def signedForm (x : ZMod 2 × ZMod 2) : ℂˣ :=
  Units.map (Int.castRingHom ℂ : ℤ →* ℂ) (toricSign x x * (-1) ^ x.1.val)

/-- The twist with these values. -/
abbrev signedTwist : 𝟭 ToricCat ≅ 𝟭 ToricCat :=
  Pointed.autOfUnits signedForm

/-- It is a ribbon structure. -/
theorem isRibbon_signedTwist : IsRibbon signedTwist := by
  rw [signedTwist, Pointed.isRibbon_autOfUnits_iff, Pointed.isTwist_autOfUnits_iff]
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · simp only [signedForm, toricBichar, Bicharacter.ofSign, ← map_mul]
    congr 1
    revert x y
    decide
  · simp only [signedForm]
    congr 1
    revert x
    decide

/-- The dimensions are not all equal: it is `-1` at `(1, 0)` and `1` at `0`. -/
theorem ribbonScalarDim_signedTwist :
    ribbonScalarDim ℂ signedTwist (⟨(1, 0)⟩ : ToricCat) = -1 ∧
      ribbonScalarDim ℂ signedTwist (⟨0⟩ : ToricCat) = 1 := by
  constructor <;> erw [Pointed.ribbonScalarDim_autOfUnits] <;>
    simp [signedForm, toricSign, toricBichar, Bicharacter.ofSign, ZMod.val_one]

/-- A strand `x` linked once by a strand `y` is the double braiding times the dimension of `x`. -/
theorem scalar_loopMap_signed (x y : ZMod 2 × ZMod 2) :
    Pointed.scalar (loopMap signedTwist (⟨x⟩ : ToricCat) ⟨y⟩) =
      (toricBichar.toFun x y * toricBichar.toFun y x : ℂˣ) *
        ribbonScalarDim ℂ signedTwist (⟨x⟩ : ToricCat) := by
  rw [loopMap, rightEval, Pointed.ribbonScalarDim_autOfUnits]
  simp only [Pointed.scalar_comp, Pointed.scalar_whiskerLeft,
    Pointed.scalar_whiskerRight, Pointed.scalar_tensorHom, Pointed.scalar_associator_hom,
    Pointed.scalar_associator_inv, Pointed.scalar_leftUnitor_hom, Pointed.scalar_leftUnitor_inv,
    Pointed.scalar_coevaluation, Pointed.scalar_evaluation, Pointed.scalar_braiding_hom,
    Pointed.scalar_autOfUnits_hom_app, Pointed.deg_rightDual]
  simp only [Bicharacter.neg_left, Bicharacter.neg_right, inv_inv, Units.val_mul]
  ring

/-- So times the dimension of `y` it is the entry of the S-matrix. -/
theorem dim_mul_loop_eq_sMatrix_signed (a c : SimpleClass ToricCat) :
    ribbonScalarDim ℂ signedTwist c.out * Pointed.scalar (loopMap signedTwist a.out c.out) =
      sMatrix ℂ signedTwist a c := by
  rw [show a.out = (⟨Pointed.simpleClassEquiv a⟩ : ToricCat) from
      congrArg Pointed.mk (Pointed.deg_out a),
    show c.out = (⟨Pointed.simpleClassEquiv c⟩ : ToricCat) from
      congrArg Pointed.mk (Pointed.deg_out c),
    scalar_loopMap_signed, Pointed.sMatrix_autOfUnits, Pointed.ribbonScalarDim_autOfUnits,
    Pointed.ribbonScalarDim_autOfUnits]
  simp only [← Units.val_mul]
  congr 1
  generalize Pointed.simpleClassEquiv a = x
  generalize Pointed.simpleClassEquiv c = y
  simp only [toricBichar, Bicharacter.ofSign, signedForm, ← map_mul]
  congr 1
  revert x y
  decide

/-- The loop on words is the loop. -/
theorem scalar_loopWord_signed (V X Y : ToricCat) :
    Pointed.scalar (loopWord signedTwist V X Y) = Pointed.scalar (loopMap signedTwist X Y) := by
  refine (Pointed.scalar_comp (X ◁ (ρ_ Xᘁ).hom)
    (loopMap signedTwist X Y ≫ Y ◁ (ρ_ Yᘁ).inv)).trans
      ((congrArg₂ (· * ·) (Pointed.scalar_rightUnitor_hom Xᘁ)
        (Pointed.scalar_comp _ (Y ◁ (ρ_ Yᘁ).inv))).trans ?_)
  refine (one_mul _).trans ((congrArg₂ (· * ·) rfl (Pointed.scalar_rightUnitor_inv Yᘁ)).trans ?_)
  exact mul_one _

/-- A morphism from an equality of objects has scalar `1`. -/
theorem scalar_eqToHom_signed {a c : ToricCat} (h : a = c) : Pointed.scalar (eqToHom h) = 1 := by
  subst h
  exact Pointed.scalar_id a

variable {hθ : IsRibbon signedTwist} {hC : IsSemisimple ToricCat ∧ Finite (SimpleClass ToricCat)}
  {τ : ExtendedModularFunctor ToricCat signedTwist hθ hC} {r : ℂ}

/-- With unequal dimensions too the S-move from the summand of `i` to that of `j` is the entry
`s_{ij} / r`: the dimension in it is that of `j`, the loop carrying that of `i`. -/
theorem sMove_signed (H : τ.HasModularData r) {S T : ParametrizedSurface}
    (P : StandardSphere S 3) (G : Gluing S (P.order 1) (P.order 2) T)
    (ta tb : T.surface.carrier ≃ₜ T.surface.carrier)
    (hta : T.IsTwistAlong (G.toFun '' (S.disc (P.order 1) '' Metric.sphere 0 1)) ta)
    (htb : T.IsTwistAlong (G.toFun '' (P.model '' ((fun z : ℂ => (z : OnePoint ℂ)) ''
      segment ℝ (5 / 2) (7 / 2)))) tb)
    (f : Morphism T T) (hf : f.IsRepresentedBy ((ta.trans tb).trans ta)) (hw : f.weight = 0)
    (l : T.index → ToricCat) (i j : SimpleClass ToricCat)
    (hs : [𝟙_ ToricCat, i.out, (i.out)ᘁ] = List.ofFn fun k =>
      G.labels i.out (i.out)ᘁ (fun c => l (f.perm c)) (P.order k))
    (ht : [𝟙_ ToricCat, j.out, (j.out)ᘁ] = List.ofFn fun k =>
      G.labels j.out (j.out)ᘁ l (P.order k))
    (u : 𝟙_ ToricCat ⟶ tensorWord [𝟙_ ToricCat, i.out, (i.out)ᘁ]) :
    letI : DecidableEq (SimpleClass ToricCat) := fun a c => Classical.propDecidable (a = c)
    Pointed.scalar (τ.sphereIso P _ (τ.glueIso G l (τ.map f l ((τ.glueIso G _).symm
        (DirectSum.lof ℂ _
          (fun i => (τ.space S).obj (G.labels i.out (i.out)ᘁ fun c => l (f.perm c))) i
          ((τ.sphereIso P _).symm (u ≫ eqToHom (congrArg tensorWord hs)))))) j)) =
      sMatrix ℂ signedTwist i j / r * Pointed.scalar u := by
  refine (congrArg Pointed.scalar
    (H.sMove P G ta tb hta htb f hf hw l (𝟙_ ToricCat) i j hs ht u)).trans ?_
  rw [← dim_mul_loop_eq_sMatrix_signed]
  refine (congrArg (ribbonScalarDim ℂ signedTwist j.out / r * ·) ((Pointed.scalar_comp _ _).trans
    (congrArg (Pointed.scalar u * ·) ((Pointed.scalar_comp _ _).trans
      (congrArg₂ (· * ·) (scalar_loopWord_signed _ _ _) (scalar_eqToHom_signed _)))))).trans ?_
  ring

end UnequalDimensions

section Direction

/-- A half twist is anticlockwise: at radius `9/5` about the midpoint, where it has made half of
its half turn, it takes the point above the midpoint to the point left of it. -/
theorem isHalfTwistAt_anticlockwise {S T : ParametrizedSurface} {n : ℕ} {P : StandardSphere S n}
    {Q : StandardSphere T n} {k : ℕ} {h : S.surface.carrier ≃ₜ T.surface.carrier}
    (hh : P.IsHalfTwistAt Q k h) :
    h (P.model (2 * k + 1 + 9 / 5 * Complex.I : ℂ)) = Q.model (2 * k + 1 - 9 / 5 : ℂ) := by
  rw [hh]
  congr 2
  rw [show (2 * k + 1 + 9 / 5 * Complex.I : ℂ) - (2 * k + 1) = 9 / 5 * Complex.I by ring]
  have hn : ‖(9 / 5 * Complex.I : ℂ)‖ = 9 / 5 := by simp
  have far : ∀ a : ℂ, a.re ^ 2 = 1 → a.im = 0 → 3 / 5 ≤ ‖(9 / 5 * Complex.I : ℂ) - a‖ := by
    intro a ha ha'
    have h1 := Complex.abs_im_le_norm ((9 / 5 * Complex.I : ℂ) - a)
    simp [ha'] at h1
    linarith
  rw [Surface.Planar.halfTwist, Function.comp_apply, Function.comp_apply,
    Surface.Planar.turn_of_ge (by norm_num) (far 1 (by simp) (by simp)),
    Surface.Planar.turn_of_ge (by norm_num) (far (-1) (by simp) (by simp))]
  have hp : Surface.Planar.profile (8 / 5) 2 (9 / 5) = 1 / 2 := by
    norm_num [Surface.Planar.profile]
  rw [Surface.Planar.turn, sub_zero, hn, hp, zero_add]
  rw [show ((Real.pi * (1 / 2) : ℝ) : ℂ) * Complex.I = (Real.pi / 2 : ℂ) * Complex.I by
    push_cast; ring, Complex.exp_pi_div_two_mul_I]
  linear_combination (9 / 5 : ℂ) * Complex.I_sq

end Direction

section ThreeHoles

variable {S T : ParametrizedSurface} {P : StandardSphere S 3} {Q : StandardSphere T 3}

/-- **The Dehn twist about the middle of three holes** fixes the hole, turns the collar
anticlockwise and acts by the twist of the middle label. -/
theorem isTurnAt_middle {h : S.surface.carrier ≃ₜ S.surface.carrier} (hh : P.IsTurnAt 1 h) :
    h (P.model (5 / 2 : ℂ)) = P.model (5 / 2 : ℂ) ∧
    h (P.model (2 + 21 / 40 : ℂ)) = P.model (2 - 21 / 40 * Complex.I : ℂ) ∧
    ∀ {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
      [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {hθ : IsRibbon θ}
      {hC : IsSemisimple C ∧ Finite (SimpleClass C)} (τ : ExtendedModularFunctor C θ hθ hC)
      (f : Morphism S S), f.IsRepresentedBy h → f.weight = 0 →
      ∀ (V : C) (x : (τ.space S).obj fun _ => V),
        τ.sphereIso P (fun _ => V) (τ.map f (fun _ => V) x) =
          τ.sphereIso P (fun _ => V) x ≫ V ◁ θ.hom.app V ▷ (V ⊗ 𝟙_ C) := by
  refine ⟨?_, ?_, fun τ f hf hw V x => ?_⟩
  · exact isTurnAt_inside hh (by norm_num)
  · have := isTurnAt_quarter hh
    norm_num at this ⊢
    exact this
  · exact (τ.ribbonData.twist P [V] V [V] f h hf hw hh (fun _ => V) rfl rfl x).trans
      (congrArg (τ.sphereIso P _ x ≫ ·) ((Category.id_comp _).trans (Category.comp_id _)))

/-- **The half twist of the last two of three holes** exchanges them anticlockwise, fixes far points
and acts by the braiding. -/
theorem isHalfTwistAt_last {h : S.surface.carrier ≃ₜ T.surface.carrier}
    (hh : P.IsHalfTwistAt Q 1 h) :
    h (P.model (2 : ℂ)) = Q.model (4 : ℂ) ∧ h (P.model (4 : ℂ)) = Q.model (2 : ℂ) ∧
    h (P.model (3 + 9 / 5 * Complex.I : ℂ)) = Q.model (3 - 9 / 5 : ℂ) ∧
    h (P.model (6 : ℂ)) = Q.model (6 : ℂ) ∧
    ∀ {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
      [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {hθ : IsRibbon θ}
      {hC : IsSemisimple C ∧ Finite (SimpleClass C)} (τ : ExtendedModularFunctor C θ hθ hC)
      (f : Morphism S T), f.IsRepresentedBy h → f.weight = 0 →
      ∀ (V : C) (x : (τ.space S).obj fun _ => V),
        τ.sphereIso Q (fun _ => V) (τ.map f (fun _ => V) x) =
          τ.sphereIso P (fun _ => V) x ≫ V ◁ ((α_ V V (𝟙_ C)).inv ≫ (β_ V V).hom ▷ 𝟙_ C ≫
            (α_ V V (𝟙_ C)).hom) := by
  refine ⟨?_, ?_, ?_, ?_, fun τ f hf hw V x => ?_⟩
  · rw [hh]
    norm_num
    rw [Surface.Planar.halfTwist_left (by simp)]
    norm_num
  · rw [hh]
    norm_num
    rw [Surface.Planar.halfTwist_right (by simp)]
    norm_num
  · have := isHalfTwistAt_anticlockwise hh
    norm_num at this ⊢
    exact this
  · exact isHalfTwistAt_outside hh (by norm_num)
  · exact (τ.ribbonData.braiding P Q [V] V V [] f h hf hw hh (fun _ => V) rfl rfl x).trans
      (congrArg (τ.sphereIso P _ x ≫ ·) ((Category.id_comp _).trans (Category.comp_id _)))

end ThreeHoles

section SMove

open FurtherTheory.SMoveTorus

variable {τ : ExtendedModularFunctor C θ hθ hC} {r : ℂ}

open Classical in
/-- The vector of the summand of `i` has no coordinate at other simple objects. -/
theorem sphereIso_glueIso_torusVec (τ : ExtendedModularFunctor C θ hθ hC) (i j : SimpleClass C) :
    τ.sphereIso threeHoledStandard _ (τ.glueIso gluing _ (torusVec τ i) j) =
      (if i = j then 1 else 0 : ℂ) •
        (coevWord j.out ≫ eqToHom (congrArg tensorWord (word_gluing _ _))) := by
  split_ifs with h
  · rw [h, glueIso_torusVec_self, LinearEquiv.apply_symm_apply, one_smul]
  · rw [glueIso_torusVec_of_ne τ h, map_zero, zero_smul]

variable [IsFusion ℂ C]

/-- **Modular data exist only over a modular category**, and `r` is a square root of its
dimension. -/
theorem isModular_of_hasModularData (H : τ.HasModularData r) :
    IsModular ℂ θ ∧ r ^ 2 = premodularDim ℂ θ := by
  have := hC.2
  let := Fintype.ofFinite (SimpleClass C)
  have h : IsModular ℂ θ := isModular_of_map_sMorphism (map_sMorphism_torusVec H)
  exact ⟨h, H.sq_eq.trans (if_pos h.1).symm⟩

omit [BraidedCategory C] in
/-- The morphisms into such a word are the multiples of the coevaluation. -/
theorem exists_smul_coevWord (i : SimpleClass C)
    (g : 𝟙_ C ⟶ tensorWord [𝟙_ C, i.out, (i.out)ᘁ]) : ∃ c : ℂ, c • coevWord i.out = g := by
  obtain ⟨c, hc⟩ := BordismPresentation.exists_smul_coevaluation ℂ i.out
    (g ≫ (λ_ (i.out ⊗ ((i.out ᘁ : C) ⊗ 𝟙_ C))).hom ≫ i.out ◁ (ρ_ (i.out ᘁ : C)).hom)
  have e : ∀ f : 𝟙_ C ⟶ 𝟙_ C ⊗ (i.out ⊗ ((i.out ᘁ : C) ⊗ 𝟙_ C)),
      (f ≫ (λ_ _).hom ≫ i.out ◁ (ρ_ (i.out ᘁ : C)).hom) ≫
        i.out ◁ (ρ_ (i.out ᘁ : C)).inv ≫ (λ_ _).inv = f := fun f => by simp
  exact ⟨c, (Linear.smul_comp _ _ _ c _ _).symm.trans
    ((congrArg (· ≫ i.out ◁ (ρ_ (i.out ᘁ : C)).inv ≫ (λ_ _).inv) hc).trans (e g))⟩

/-- The vectors of the simple objects span the space of the torus without label. -/
theorem span_torusVec (τ : ExtendedModularFunctor C θ hθ hC) :
    ⊤ ≤ Submodule.span ℂ (Set.range (torusVec τ)) := by
  have := hC.2
  let := Fintype.ofFinite (SimpleClass C)
  intro x _
  have h : ∀ j, ∃ c : ℂ, c • (coevWord j.out ≫ eqToHom (congrArg tensorWord (word_gluing _ _))) =
      τ.sphereIso threeHoledStandard _ (τ.glueIso gluing _ x j) := fun j => by
    obtain ⟨c, hc⟩ := exists_smul_coevWord j (τ.sphereIso threeHoledStandard _
      (τ.glueIso gluing _ x j) ≫ eqToHom (congrArg tensorWord (word_gluing _ _)).symm)
    exact ⟨c, by rw [← Linear.smul_comp, hc, Category.assoc, eqToHom_trans, eqToHom_refl,
      Category.comp_id]⟩
  choose c hc using h
  have e : x = ∑ i, c i • torusVec τ i := (τ.glueIso gluing _).injective (DFinsupp.ext fun j =>
    (τ.sphereIso threeHoledStandard _).injective (by
      rw [← hc j, map_sum, DFinsupp.finsetSum_apply, map_sum, Finset.sum_eq_single j
        (fun i _ hi => by rw [map_smul, DirectSum.smul_apply, map_smul,
          sphereIso_glueIso_torusVec, if_neg hi, zero_smul, smul_zero])
        fun h => absurd (Finset.mem_univ j) h, map_smul, DirectSum.smul_apply, map_smul,
        sphereIso_glueIso_torusVec, if_pos rfl, one_smul]))
  exact e ▸ Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- They are independent. -/
theorem linearIndependent_torusVec (τ : ExtendedModularFunctor C θ hθ hC) :
    LinearIndependent ℂ (torusVec τ) := by
  have := hC.2
  let := Fintype.ofFinite (SimpleClass C)
  exact Fintype.linearIndependent_iff.2 fun _ h => congrFun (eq_zero_of_sum_torusVec τ h)

/-- The vectors of the simple objects are a basis of the space of the torus without label. -/
def torusBasis (τ : ExtendedModularFunctor C θ hθ hC) :
    Module.Basis (SimpleClass C) ℂ ((τ.space oneHoled).obj fun _ => 𝟙_ C) :=
  .mk (linearIndependent_torusVec τ) (span_torusVec τ)

theorem torusBasis_apply (i : SimpleClass C) : torusBasis τ i = torusVec τ i :=
  Module.Basis.mk_apply _ _ i

/-- **Value.**  The torus without label has one dimension for each simple object. -/
theorem finrank_torus (τ : ExtendedModularFunctor C θ hθ hC) :
    Module.finrank ℂ ((τ.space oneHoled).obj fun _ => 𝟙_ C) = Nat.card (SimpleClass C) :=
  Module.finrank_eq_nat_card_basis (torusBasis τ)

/-- The S-move on the space of the torus without label. -/
def torusS (τ : ExtendedModularFunctor C θ hθ hC) :
    Module.End ℂ ((τ.space oneHoled).obj fun _ => 𝟙_ C) :=
  (τ.map sMorphism fun _ => 𝟙_ C).toLinearMap

/-- The inverse of the Dehn twist about the seam on this space. -/
def torusT (τ : ExtendedModularFunctor C θ hθ hC) :
    Module.End ℂ ((τ.space oneHoled).obj fun _ => 𝟙_ C) :=
  (τ.map seamTwistMorphism fun _ => 𝟙_ C).symm.toLinearMap

section Matrices

variable [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)]

omit [DecidableEq (SimpleClass C)] in
/-- **The S-matrix.**  On the torus without label the S-move has the entries `s_{ij} / r`. -/
theorem torusS_torusBasis (H : τ.HasModularData r) (i : SimpleClass C) :
    torusS τ (torusBasis τ i) = ∑ j, (sMatrix ℂ θ i j / r) • torusBasis τ j := by
  simp only [torusBasis_apply]
  exact map_sMorphism_torusVec H i

/-- **The S-matrix.**  In this basis the matrix of the S-move is the S-matrix divided by `r`. -/
theorem toMatrix_torusS (H : τ.HasModularData r) :
    LinearMap.toMatrix (torusBasis τ) (torusBasis τ) (torusS τ) = r⁻¹ • sMatrix ℂ θ := by
  ext i j
  rw [LinearMap.toMatrix_apply, torusS_torusBasis H, map_sum, Finsupp.finsetSum_apply]
  simp only [map_smul, Module.Basis.repr_self]
  simp [Finsupp.single_apply, sMatrix_symm ℂ θ j i, div_eq_inv_mul]

/-- **The T-matrix.**  The matrix of the inverse Dehn twist about the seam is the T-matrix. -/
theorem toMatrix_torusT (τ : ExtendedModularFunctor C θ hθ hC) :
    LinearMap.toMatrix (torusBasis τ) (torusBasis τ) (torusT τ) = tMatrix ℂ θ := by
  have h : ∀ i, torusT τ (torusBasis τ i) = (twistScalar ℂ θ i.out)⁻¹ • torusBasis τ i := fun i =>
    (LinearEquiv.symm_apply_eq _).2 (by
      rw [map_smul, torusBasis_apply, map_seamTwistMorphism_torusVec, smul_smul,
        inv_mul_cancel₀ (twistScalar_out_ne_zero ℂ θ i), one_smul])
  ext i j
  rw [LinearMap.toMatrix_apply, h, map_smul, Module.Basis.repr_self, tMatrix]
  rcases eq_or_ne i j with rfl | hij
  · simp
  · simp [hij]

omit [DecidableEq (SimpleClass C)] in
/-- **The anomaly is the central charge**: `r` over the Gauss sum of the inverse twists. -/
theorem anomaly_mul_gaussSum (H : τ.HasModularData r) :
    (τ.anomaly : ℂ) * gaussSum ℂ θ (-1) = r := by
  obtain ⟨G, hG⟩ := exists_gluing_holedTorus _ (Manifold.FlatTorus.windingClassOne_ne_zero ℝ)
  exact anomaly_mul_gaussSum_of_hasModularData H G hG

omit [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)] in
/-- **The relation of order three**: `(S T)³` is `S²` up to the anomaly. -/
theorem torusS_mul_torusT_pow_three (H : τ.HasModularData r) :
    (τ.anomaly : ℂ) • (torusS τ * torusT τ) ^ 3 = torusS τ ^ 2 := by
  classical
  have := hC.2
  let := Fintype.ofFinite (SimpleClass C)
  apply (LinearMap.toMatrixAlgEquiv (torusBasis τ)).injective
  have hS : LinearMap.toMatrixAlgEquiv (torusBasis τ) (torusS τ) = _ := toMatrix_torusS H
  have hT : LinearMap.toMatrixAlgEquiv (torusBasis τ) (torusT τ) = _ := toMatrix_torusT τ
  rw [map_smul, map_pow, map_mul, map_pow, hS, hT, smul_mul_assoc, smul_pow, smul_pow,
    (isModular_of_hasModularData H).1.sMatrix_mul_tMatrix_pow_three ℂ, smul_smul, smul_smul]
  congr 1
  have h := H.ne_zero
  have h' := anomaly_mul_gaussSum H
  field_simp
  linear_combination h'

end Matrices

/-- **The S-move squares to the charge conjugation**, for every modular functor. -/
theorem torusS_torusS (τ : ExtendedModularFunctor C θ hθ hC) (i : SimpleClass C) :
    torusS τ (torusS τ (torusBasis τ i)) = torusBasis τ (SimpleClass.dual ℂ i) := by
  obtain ⟨G, hG⟩ := exists_gluing_holedTorus _ (Manifold.FlatTorus.windingClassOne_ne_zero ℝ)
  simp only [torusBasis_apply]
  exact map_sMorphism_map_sMorphism_torusVec τ G hG i

/-- **Parameter.**  The entries of the S-move alone force `r` to be a square root of the
dimension. -/
theorem sq_eq_of_torusS [Fintype (SimpleClass C)]
    (h : ∀ i, torusS τ (torusBasis τ i) = ∑ j, (sMatrix ℂ θ i j / r) • torusBasis τ j) :
    r ^ 2 = premodularDim ℂ θ := by
  obtain ⟨G, hG⟩ := exists_gluing_holedTorus _ (Manifold.FlatTorus.windingClassOne_ne_zero ℝ)
  simp only [torusBasis_apply] at h
  exact sq_eq_premodularDim_of_map_sMorphism h G hG

end SMove

section TorusLine

open FurtherTheory.SMoveTorus

/-- **Parameter.**  The S-move on the torus determines `r`: the trivial theory has modular data
exactly for `r = 1`. -/
theorem lineTheory_hasModularData_iff (r : ℂ) :
    lineTheory.HasModularData r ↔ r = 1 := by
  refine ⟨fun H => ?_, fun h => h ▸ lineTheory_hasModularData⟩
  let : DecidableEq (SimpleClass UnitCat) := fun a b => Classical.propDecidable (a = b)
  let i : SimpleClass UnitCat := default
  have h := H.sMove threeHoledStandard gluing _ _ isTwistAlong_seam isTwistAlong_longitude
    sMorphism sMorphism_isRepresentedBy rfl (fun _ => 𝟙_ UnitCat) (𝟙_ UnitCat) i i
    (word_gluing _ _) (word_gluing _ _) ((scalarEquiv _ _).symm 1)
  have h' := congrArg Pointed.scalar h
  change (lineGlue 1 ((lineGlue 1).symm _)) i = _ at h'
  erw [(lineGlue 1).apply_symm_apply] at h'
  replace h' := (DFinsupp.single_eq_same.symm.trans h')
  change Pointed.scalar ((scalarEquiv _ _).symm (1 : ℂ) ≫
      eqToHom (congrArg tensorWord (word_gluing _ _))) =
    (ribbonScalarDim ℂ unitTwist i.out / r) * Pointed.scalar _ at h'
  simp only [Pointed.scalar_comp, scalar_eqToHom, scalar_loopWord, ribbonScalarDim_unitCat,
    mul_one] at h'
  have e : ∀ x y : UnitCat, Pointed.scalar ((scalarEquiv x y).symm 1) = 1 := fun _ _ => rfl
  simpa [e, eq_comm] using h'

end TorusLine

section CyclicThree

open VecG groupCohomology.mulAbelianCocycles₃

/-- The graded spaces of `ℤ/3` with braiding `ω ^ (x y)`. -/
abbrev ThreeCat : Type 1 :=
  VecG ℂ (toCocycle cyclicThreeComplex)

variable {hθ₃ : IsRibbon (twist cyclicThreeComplex)}
  {hC₃ : IsSemisimple ThreeCat ∧ Finite (SimpleClass ThreeCat)}
  {τ : ExtendedModularFunctor ThreeCat (twist cyclicThreeComplex) hθ₃ hC₃} {r : ℂ}

/-- In this modular category the S-move has the entries `ω ^ (2 g h) / r`. -/
theorem torusS_classThreeComplex (H : τ.HasModularData r) (g : Multiplicative (ZMod 3)) :
    torusS τ (torusBasis τ (classThreeComplex g)) = ∑ h,
      ((cubeRootUnit : ℂ) ^ (2 * (g.toAdd.val * h.toAdd.val)) / r) •
        torusBasis τ (classThreeComplex h) := by
  have := hC₃.2
  let := Fintype.ofFinite (SimpleClass ThreeCat)
  rw [torusS_torusBasis H, ← (simpleClassEquiv ℂ (toCocycle cyclicThreeComplex)).sum_comp]
  change ∑ h, (sMatrix ℂ (twist cyclicThreeComplex) _ (classThreeComplex h) / r) •
    torusBasis τ (classThreeComplex h) = _
  simp only [sMatrix_cyclicThreeComplex]

/-- **Parameter.**  Here `r` is a square root of three. -/
theorem sq_eq_three (H : τ.HasModularData r) : r ^ 2 = 3 := by
  rw [(isModular_of_hasModularData H).2, premodularDim_twist, Nat.card_congr Multiplicative.toAdd,
    Nat.card_zmod]
  norm_num

/-- **Value.**  Here the anomaly is `i` or `-i`, according to the choice of `r`. -/
theorem anomaly_sq_eq_neg_one (H : τ.HasModularData r) : (τ.anomaly : ℂ) ^ 2 = -1 := by
  have := hC₃.2
  let := Fintype.ofFinite (SimpleClass ThreeCat)
  have h3 := sq_eq_three H
  have hω := (IsPrimitiveRoot.coe_units_iff.2 isPrimitiveRoot_cubeRootUnit).geom_sum_eq_zero
    (by decide)
  have h1 : (cubeRootUnit : ℂ) ^ 3 = 1 := congrArg Units.val cubeRootUnit_pow_three
  have h (m : ℕ) : ((cubeRootUnit ^ m : ℂˣ) : ℂ) ^ ((-1 : ℤˣ) : ℤ) =
      (cubeRootUnit : ℂ) ^ (2 * m) := by
    rw [Units.val_neg, Units.val_one, zpow_neg_one, Units.val_pow_eq_pow_val]
    refine inv_eq_of_mul_eq_one_left ?_
    rw [← pow_add, show 2 * m + m = 3 * m by ring, pow_mul, h1, one_pow]
  rw [← anomaly_mul_gaussSum H, mul_pow, gaussSum_twist, ← Multiplicative.ofAdd.sum_comp,
    show ∑ x : ZMod 3, ((cyclicThreeComplex.1.2 (Multiplicative.ofAdd x)
      (Multiplicative.ofAdd x) : ℂˣ) : ℂ) ^ ((-1 : ℤˣ) : ℤ) = _ from
      (Fin.sum_univ_three _).trans (congrArg₂ (· + ·) (congrArg₂ (· + ·) (h 0) (h 1)) (h 4))] at h3
  generalize (cubeRootUnit : ℂ) = w at h1 h3 hω
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hω
  have h8 : w ^ (2 * 4) = w ^ 2 := by linear_combination (w ^ 5 + w ^ 2) * h1
  have hs : (w ^ (2 * 0) + w ^ (2 * 1) + w ^ 2) ^ 2 = -3 := by
    linear_combination 4 * (w ^ 2 - w + 1) * hω
  rw [h8, hs] at h3
  linear_combination (-1 / 3) * h3

end CyclicThree

section DegenerateTwo

open VecG groupCohomology.mulAbelianCocycles₃

/-- The trivial braiding on the graded spaces of `ℤ/2`. -/
def trivialTwo : groupCohomology.mulAbelianCocycles₃ (Multiplicative (ZMod 2)) ℂˣ :=
  cyclic 1 (one_pow _) (one_pow _)

/-- **Non-example.**  Over this degenerate category no functor has modular data. -/
theorem not_hasModularData_trivialTwo {hθ₂ : IsRibbon (twist trivialTwo)}
    {hC₂ : IsSemisimple (VecG ℂ (toCocycle trivialTwo)) ∧
      Finite (SimpleClass (VecG ℂ (toCocycle trivialTwo)))}
    (τ : ExtendedModularFunctor (VecG ℂ (toCocycle trivialTwo)) (twist trivialTwo) hθ₂ hC₂)
    (r : ℂ) : ¬τ.HasModularData r := by
  classical
  intro H
  let e := simpleClassEquiv ℂ (toCocycle trivialTwo)
  let := Fintype.ofEquiv _ e
  let c : SimpleClass (VecG ℂ (toCocycle trivialTwo)) → ℂ := fun a =>
    if e.symm a = 1 then 1 else -1
  have hs : ∀ g h, sMatrix ℂ (twist trivialTwo) (e g) (e h) = 1 := fun g h =>
    (endScalar_sPairing_twist_out trivialTwo g h).trans
      (by simp [trivialTwo, cyclic, groupCohomology.cyclicBraid])
  have h0 := Matrix.eq_zero_of_vecMul_eq_zero
    ((isModular_of_hasModularData H).1.isUnit_det_sMatrix ℂ).ne_zero (v := c) (funext fun j => by
    obtain ⟨h, rfl⟩ := e.surjective j
    change ∑ i, c i * sMatrix ℂ (twist trivialTwo) i (e h) = 0
    rw [← e.sum_comp]
    simp only [hs, mul_one, c, e.symm_apply_apply]
    rw [← Multiplicative.ofAdd.sum_comp]
    refine (Fin.sum_univ_two _).trans ?_
    rw [if_pos (by rfl), if_neg (by decide), add_neg_cancel])
  simpa [c] using congrFun h0 (e 1)

end DegenerateTwo

section SimpleUnit

variable [IsFusion ℂ C] (τ : ExtendedModularFunctor C θ hθ hC)

include τ in
/-- **Normalisation.**  In a fusion category the sphere without holes gives a line. -/
theorem finrank_sphereZero (l : (holes 0).index → C) :
    Module.finrank ℂ ((τ.space (holes 0)).obj l) = 1 := by
  rw [(sphereZero τ l).finrank_eq]
  exact (LinearEquiv.finrank_eq (LinearEquiv.ofBijective (Algebra.linearMap ℂ (End (𝟙_ C)))
    IsFusion.unit_end)).symm.trans (Module.finrank_self ℂ)

include τ in
/-- With one hole it gives a line for the label `𝟙` and zero for another simple label. -/
theorem finrank_sphereOne (i : SimpleClass C) :
    Module.finrank ℂ ((τ.space (holes 1)).obj fun _ => 𝟙_ C) = 1 ∧
      (IsEmpty (i.out ≅ 𝟙_ C) → Module.finrank ℂ ((τ.space (holes 1)).obj fun _ => i.out) = 0) := by
  refine ⟨?_, fun hi => ?_⟩
  · rw [(sphereOne τ _).finrank_eq]
    exact (LinearEquiv.finrank_eq (LinearEquiv.ofBijective (Algebra.linearMap ℂ (End (𝟙_ C)))
      IsFusion.unit_end)).symm.trans (Module.finrank_self ℂ)
  · rw [(sphereOne τ _).finrank_eq]
    have : Simple (𝟙_ C) := IsFusion.simple_unit ℂ C
    have : Subsingleton (𝟙_ C ⟶ i.out) := ⟨fun f g => by
      have h : ∀ f : 𝟙_ C ⟶ i.out, f = 0 := fun f => by
        obtain ⟨a, ha⟩ := IsLocallyFinite.abelian ℂ (C := C)
        subst ha
        by_contra hf
        exact hi.false (@asIso _ _ _ _ f (isIso_of_hom_simple hf)).symm
      rw [h f, h g]⟩
    exact Module.finrank_zero_of_subsingleton

include τ in
/-- With two holes labelled by simple objects it gives a line for a dual pair and zero otherwise. -/
theorem finrank_sphereTwo (i : SimpleClass C) :
    Module.finrank ℂ ((τ.space (holes 2)).obj ![i.out, ((i.out)ᘁ : C)]) = 1 ∧
      ∀ j, j ≠ SimpleClass.dual ℂ i →
        Module.finrank ℂ ((τ.space (holes 2)).obj ![i.out, j.out]) = 0 := by
  refine ⟨?_, fun j hj => ?_⟩
  · rw [(τ.sphereIso (standard 2) _).finrank_eq]
    refine (LinearEquiv.finrank_eq (Linear.homCongr ℂ (Iso.refl _)
      (whiskerLeftIso i.out (ρ_ (i.out ᘁ : C))))).trans ?_
    refine finrank_eq_one (η_ i.out (i.out)ᘁ) (fun h => ?_)
      (BordismPresentation.exists_smul_coevaluation ℂ i.out)
    refine FurtherTheory.SMoveTorus.coevWord_ne_zero θ i ?_
    rw [FurtherTheory.SMoveTorus.coevWord, h, Limits.zero_comp]
  · rw [(τ.sphereIso (standard 2) _).finrank_eq]
    refine (LinearEquiv.finrank_eq (Linear.homCongr ℂ (Iso.refl _)
      (whiskerLeftIso i.out (ρ_ j.out)))).trans ?_
    have : Subsingleton (𝟙_ C ⟶ i.out ⊗ j.out) := ⟨fun f g => by
      rw [BordismPresentation.hom_unit_tensor_out_eq_zero (k := ℂ) hj f,
        BordismPresentation.hom_unit_tensor_out_eq_zero (k := ℂ) hj g]⟩
    exact Module.finrank_zero_of_subsingleton

end SimpleUnit

end TensorCat.ExtendedModularFunctorSanity

end Tests
