import Canon.StringNet.Plaquette
import Canon.StringNet.Loop.Sanity
import Canon.Lemmas.BordismPresentation.StringNet.Ground.Comparison
import Canon.Lemmas.StringNet.CrossRelations
import Canon.Lemmas.StringNet.PlaquetteAlgebra
import Canon.Lemmas.TensorCat.PointedSkelPivotal
import Canon.Lemmas.TensorCat.PointedSkelSimpleClass

/-!
# Tests for the plaquette operators of the string-net model

* For any pivotal category: the operator that adds loops takes the class of a coloured graph to
  the class of the graph with the loops added, and the plaquette operator does not depend on the
  choice of the representatives of the simple objects, of the orientation of the edges or of
  the first sides of the faces.
* Theorem 3.9 of the source, for a fusion category that is spherical, the field being
  algebraically closed with characteristic zero: the plaquette operators are commuting
  idempotents, a vector and its image under a plaquette operator have the same class in the
  closed surface, and the vectors fixed by all plaquette operators map isomorphically onto the
  string-net space of the closed surface.
* For the pointed category `TensorCat.PointedSkel k A` of a group `A` with any pivotal
  structure, the simple objects are the elements of `A`. In the disc a loop is contractible, so
  the plaquette operator of the sphere with one vertex is the identity when the sum of the
  squares of the dimensions is not zero. In the annulus the plaquette operator of an end takes
  the loop coloured `g` to the average, weighted by the dimensions, of the loops coloured
  `h⁻¹ g`; it is not the identity when the group is not trivial. For an infinite group the
  operator is zero.
* A worked instance: the group `{1, -1}` with the spherical structure of the sign character,
  whose simple objects have dimensions `1` and `-1`. In the annulus the plaquette operator sends
  the loop `g` to half the difference of the loops `g` and `-g`, so it changes the sign of the
  class when the label is flipped, and it is an idempotent that is neither zero nor the identity.
* For a decomposition drawn on an oriented surface the plaquette operator of a vertex is the
  operator that adds a loop around this puncture of the surface.
-/

namespace StringNet

namespace PlaquetteSanity

open CategoryTheory MonoidalCategory TensorCat PivotalCategoryB CombinatorialMapB Autonomous
  BasicSanity LoopSanity

universe w v u t s

/-! ### Any pivotal category -/

section Pivotal

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : F → D)

/-- The operator that adds loops takes the class of a coloured graph to the class of the graph
with the loops added. -/
theorem loops_apply_mk (a : V → C) (G : Graph C M o base) :
    loops k M o base a (mk k M o base G.1 G.2) =
      mk k M o base (graphWithLoops C o base a G).1 (graphWithLoops C o base a G).2 := by
  unfold loops cornerLoops
  rw [lift_mk]
  rfl

/-- The plaquette operator does not depend on the choice of the representatives of the simple
objects: any objects isomorphic to the chosen representatives give the same operator. -/
theorem plaquette_eq_of_iso (p : V) (rep : SimpleClass C → C)
    (hrep : ∀ i : SimpleClass C, Nonempty (rep i ≅ i.out)) :
    plaquette k M o base p =
      (∑ᶠ i : SimpleClass C, scalarDim k (rep i) ^ 2)⁻¹ •
        ∑ᶠ i : SimpleClass C, scalarDim k (rep i) • loops k M o base (loopAt p (rep i)) := by
  have hd : ∀ i : SimpleClass C, scalarDim k (rep i) = scalarDim k i.out := fun i =>
    scalarDim_eq_of_iso k (hrep i).some
  have hl : ∀ i : SimpleClass C,
      loops k M o base (loopAt p (rep i)) = loops k M o base (loopAt p i.out) := fun i =>
    loops_congr_iso o base _ _ fun v => by
      unfold loopAt
      split_ifs
      · exact hrep i
      · exact ⟨Iso.refl _⟩
  simp only [hd, hl]
  rfl

/-- The choice of the first sides of the faces is harmless: the plaquette operators for two
choices of a first side of every face correspond under the isomorphism of the string-net spaces
that turns the colour of every vertex around the vertex. -/
theorem rebase_plaquette {base' : F → D} (h : ∀ f, M.face (base f) = M.face (base' f)) (p : V)
    (x : space k C M o base) :
    rebase k o h (plaquette k M o base p x) = plaquette k M o base' p (rebase k o h x) :=
  StringNet.rebase_plaquette k o h p x

/-- The choice of the orientation of the edges is harmless: the plaquette operators for two
orientations correspond under the isomorphism of the string-net spaces that puts the dual
colour on the strands across the edges whose orientation changes. -/
theorem reorient_plaquette (o' : Orientation M) (p : V) (x : space k C M o base) :
    reorient k M o o' base (plaquette k M o base p x) =
      plaquette k M o' base p (reorient k M o o' base x) :=
  StringNet.reorient_plaquette o o' base p x

end Pivotal

/-! ### Spherical fusion categories -/

section Fusion

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : F → D)

/-- Theorem 3.9 (1) of the source: every plaquette operator is a projector. -/
theorem plaquette_mul_self (hbase : ∀ f, M.face (base f) = f) (p : V) :
    plaquette k (C := C) M o base p * plaquette k M o base p = plaquette k M o base p :=
  isIdempotentElem_plaquette k M o base hbase p

omit [IsAlgClosed k] [CharZero k] [IsSpherical C] in
/-- Theorem 3.9 (2) of the source: the plaquette operators of two vertices commute. -/
theorem plaquette_mul_comm (p q : V) :
    plaquette k (C := C) M o base p * plaquette k M o base q =
      plaquette k M o base q * plaquette k M o base p :=
  commute_plaquette k M o base p q

omit [CharZero k] in
/-- The plaquette operator of a vertex absorbs a loop around the vertex, at the price of the
dimension of the colour of the loop. -/
theorem plaquette_comp_loops_loopAt (hbase : ∀ f, M.face (base f) = f) (p : V) (A : C) :
    plaquette k M o base p ∘ₗ loops k M o base (loopAt p A) =
      scalarDim k A • plaquette k M o base p :=
  plaquette_mul_loops k M o base hbase p A

/-- A vector of the string-net space and its image under a plaquette operator have the same
class in the string-net space of the closed surface: there the loops of the operator are pulled
across the vertex. -/
theorem toClosed_comp_plaquette (hbase : ∀ f, M.face (base f) = f) (p : V) :
    toClosed k C M o base ∘ₗ plaquette k M o base p = toClosed k C M o base :=
  StringNet.toClosed_comp_plaquette k C M o base hbase p

/-- Theorem 3.9 (3) of the source: the map to the string-net space of the closed surface
restricts to an isomorphism from the space of the vectors fixed by every plaquette operator. -/
theorem bijective_toClosed_comp_subtype (hbase : ∀ f, M.face (base f) = f) :
    Function.Bijective (toClosed k C M o base ∘ₗ
      (⨅ p, LinearMap.ker (plaquette k (C := C) M o base p - 1)).subtype) :=
  bijective_toClosed_comp_subtype_plaquette k C M o base hbase

end Fusion

/-! ### The pointed category of a group -/

section Pointed

variable {k : Type w} [Field k] {A : Type u} [Group A] [PivotalCategoryB (PointedSkel k A)]

/-- In the disc a loop is contractible: on the sphere with one vertex the operator that adds a
loop around the vertex is the dimension of the colour of the loop. -/
theorem loops_loopAt_loopSphere {o : Orientation loopSphere} {base : Fin 2 → Fin 2}
    (hbase : ∀ f, loopSphere.face (base f) = f) (p : Fin 1) (a : PointedSkel k A) :
    loops k loopSphere o base (loopAt p a) = scalarDim k a • LinearMap.id := by
  refine hom_ext fun X ψ => ?_
  rw [loops_apply_mk k loopSphere o base _ ⟨X, ψ⟩, mk_graphWithLoops_loopSphere hbase]
  rfl

/-- On the sphere with one vertex the plaquette operator is the identity, when the sum of the
squares of the dimensions of the simple objects is not zero. -/
theorem plaquette_loopSphere {o : Orientation loopSphere} {base : Fin 2 → Fin 2}
    (hbase : ∀ f, loopSphere.face (base f) = f)
    (hD : (∑ᶠ i : SimpleClass (PointedSkel k A), scalarDim k i.out ^ 2) ≠ 0) (p : Fin 1) :
    plaquette k (C := PointedSkel k A) loopSphere o base p = LinearMap.id := by
  unfold plaquette
  simp_rw [loops_loopAt_loopSphere hbase, smul_smul, ← sq]
  rw [← finsum_smul, smul_smul, inv_mul_cancel₀ hD, one_smul]

/-- In the annulus, a loop coloured `h` around the end `0` takes the loop coloured `g` around
the annulus to the loop coloured `h⁻¹ g`. -/
theorem loops_loopAt_zero_mk_thetaGraph (h g : A) :
    loops k thetaSphere thetaOrient thetaBase (loopAt 0 (⟨h⟩ : PointedSkel k A))
        (mk k thetaSphere thetaOrient thetaBase (thetaGraph k g).1 (thetaGraph k g).2) =
      mk k thetaSphere thetaOrient thetaBase (thetaGraph k (h⁻¹ * g)).1
        (thetaGraph k (h⁻¹ * g)).2 := by
  rw [loops_apply_mk]
  refine mk_pointed_eq_mk thetaBase_face (fun e => ?_) (Finset.prod_congr rfl fun f _ => ?_)
  · rw [graphWithLoops_fst_as_theta]
    have h0 : loopAt (0 : Fin 2) (⟨h⟩ : PointedSkel k A) 0 = ⟨h⟩ := if_pos rfl
    have h1 : loopAt (0 : Fin 2) (⟨h⟩ : PointedSkel k A) 1 = 𝟙_ (PointedSkel k A) :=
      if_neg (by decide)
    rw [h0, h1]
    simp [thetaGraph]
  · rw [graphWithLoops_snd_val_theta, thetaGraph_snd_val, thetaGraph_snd_val]

/-- In the annulus, the plaquette operator of the end `0` takes the loop coloured `g` to the
sum of the loops coloured `h⁻¹ g`, weighted by the dimensions of the objects `h` and divided by
the sum of the squares of the dimensions. -/
theorem plaquette_thetaSphere_mk [Fintype A] (g : A) :
    plaquette k thetaSphere thetaOrient thetaBase 0
        (mk k thetaSphere thetaOrient thetaBase (thetaGraph k g).1 (thetaGraph k g).2) =
      (∑ h : A, scalarDim k (⟨h⟩ : PointedSkel k A) ^ 2)⁻¹ •
        ∑ h : A, scalarDim k (⟨h⟩ : PointedSkel k A) •
          mk k thetaSphere thetaOrient thetaBase (thetaGraph k (h⁻¹ * g)).1
            (thetaGraph k (h⁻¹ * g)).2 := by
  unfold plaquette
  rw [PointedSkel.finsum_simpleClass_eq_sum fun X : PointedSkel k A => scalarDim k X ^ 2,
    PointedSkel.finsum_simpleClass_eq_sum fun X : PointedSkel k A =>
      scalarDim k X • loops k thetaSphere thetaOrient thetaBase (loopAt 0 X)]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, loops_loopAt_zero_mk_thetaGraph]

/-- In the annulus the plaquette operator of an end is not the identity, when the group is not
trivial. -/
theorem plaquette_thetaSphere_ne_id [Fintype A] [Nontrivial A] :
    plaquette k (C := PointedSkel k A) thetaSphere thetaOrient thetaBase 0 ≠ LinearMap.id := by
  classical
  obtain ⟨g, hg⟩ := exists_ne (1 : A)
  intro hid
  have h1 := plaquette_thetaSphere_mk (k := k) (1 : A)
  rw [hid, LinearMap.id_apply] at h1
  have hterm : ∀ x : A, (Finsupp.single (fun e => ((thetaGraph k x).1 e).as)
      (∏ f, ((thetaGraph k x).2 f).1)) (fun _ : Fin 3 => g⁻¹) =
        if x = g⁻¹ then (1 : k) else 0 := by
    intro x
    rw [Finset.prod_congr rfl fun f _ => thetaGraph_snd_val (k := k) x f, Finset.prod_const_one]
    split_ifs with hx
    · subst hx
      exact Finsupp.single_eq_same
    · have hfun : (fun e => ((thetaGraph k x).1 e).as) ≠ fun _ : Fin 3 => g⁻¹ :=
        fun hc => hx (congrFun hc 0)
      exact Finsupp.single_eq_of_ne' hfun
  have h2 := congrArg (fun x => pointedCoeff k thetaSphere thetaOrient thetaBase thetaBase_face x
    fun _ => g⁻¹) h1
  simp only [map_smul, map_sum, pointedCoeff_mk, Finsupp.smul_apply, Finsupp.coe_finsetSum,
    Finset.sum_apply, smul_eq_mul, hterm] at h2
  have hsum : ∑ c : A, scalarDim k (⟨c⟩ : PointedSkel k A) *
      (if c⁻¹ * 1 = g⁻¹ then (1 : k) else 0) = scalarDim k (⟨g⟩ : PointedSkel k A) := by
    rw [Finset.sum_eq_single g]
    · simp
    · intro c _ hc
      rw [if_neg fun h => hc (by simpa using h), mul_zero]
    · exact fun h => absurd (Finset.mem_univ g) h
  rw [hsum, if_neg fun h => hg (inv_eq_one.1 h.symm)] at h2
  have hdg : scalarDim k (⟨g⟩ : PointedSkel k A) ≠ 0 := by
    rw [PointedSkel.scalarDim_eq_inv]
    exact inv_ne_zero (PointedSkel.pivotalChar_ne_zero g)
  rcases mul_eq_zero.1 h2.symm with h0 | h0
  · rw [inv_eq_zero] at h0
    have h3 := plaquette_thetaSphere_mk (k := k) (1 : A)
    rw [hid, LinearMap.id_apply, h0, inv_zero, zero_smul] at h3
    exact mk_pointed_ne_zero thetaBase_face
      (fun f => by rw [thetaGraph_snd_val]; exact one_ne_zero) h3
  · exact hdg h0

/-- For an infinite group the sums over the simple objects are zero, and so is the plaquette
operator. -/
theorem plaquette_eq_zero_of_infinite [Infinite A] {D V E F : Type t} [Finite D]
    (M : CombinatorialMapB D V E F) (o : Orientation M) (base : F → D) (p : V) :
    plaquette k (C := PointedSkel k A) M o base p = 0 := by
  have hsupp : (Function.support fun i : SimpleClass (PointedSkel k A) =>
      scalarDim k i.out ^ 2) = Set.univ := by
    ext i
    simp [PointedSkel.scalarDim_eq_inv, PointedSkel.pivotalChar_ne_zero]
  have hinf : Infinite (SimpleClass (PointedSkel k A)) :=
    (PointedSkel.simpleClassEquiv k A).infinite_iff.1 inferInstance
  unfold plaquette
  rw [finsum_of_infinite_support (by rw [hsupp]; exact Set.infinite_univ), inv_zero, zero_smul]

end Pointed

/-! ### A worked spherical category -/

section Sign

/-- The sign character of the units of the integers, with rational values. -/
def unitsSign : ℤˣ →* ℚˣ :=
  Units.map (Int.castRingHom ℚ : ℤ →* ℚ)

/-- The pivotal structure of the sign character on the pointed category of `{1, -1}`. -/
@[reducible] def unitsSignPivotal : PivotalCategoryB (PointedSkel ℚ ℤˣ) :=
  PointedSkel.charPivotal unitsSign

attribute [local instance] unitsSignPivotal

/-- The structure is spherical. -/
theorem isSpherical_unitsSign : IsSpherical (PointedSkel ℚ ℤˣ) := by
  rw [PointedSkel.isSpherical_iff]
  intro X
  change ((unitsSign X.as : ℚˣ) : ℚ) * ((unitsSign X.as : ℚˣ) : ℚ) = 1
  rcases Int.units_eq_one_or X.as with h | h <;> simp [h, unitsSign]

/-- The two simple objects have dimensions `1` and `-1`. -/
theorem scalarDim_unitsSign :
    scalarDim ℚ (⟨1⟩ : PointedSkel ℚ ℤˣ) = 1 ∧ scalarDim ℚ (⟨-1⟩ : PointedSkel ℚ ℤˣ) = -1 := by
  constructor <;> rw [PointedSkel.scalarDim_eq]
  · change (((unitsSign 1)⁻¹ : ℚˣ) : ℚ) = 1
    simp
  · change (((unitsSign (-1))⁻¹ : ℚˣ) : ℚ) = -1
    simp [unitsSign]

/-- In the annulus the plaquette operator takes the loop `g` to half the difference of the
loops `g` and `-g`. -/
theorem plaquette_thetaSphere_unitsSign (g : ℤˣ) :
    plaquette ℚ thetaSphere thetaOrient thetaBase 0
        (mk ℚ thetaSphere thetaOrient thetaBase (thetaGraph ℚ g).1 (thetaGraph ℚ g).2) =
      (2⁻¹ : ℚ) • (mk ℚ thetaSphere thetaOrient thetaBase (thetaGraph ℚ g).1 (thetaGraph ℚ g).2 -
        mk ℚ thetaSphere thetaOrient thetaBase (thetaGraph ℚ (-g)).1 (thetaGraph ℚ (-g)).2) := by
  rw [plaquette_thetaSphere_mk, UnitsInt.univ, Finset.sum_pair (by decide),
    Finset.sum_pair (by decide), scalarDim_unitsSign.1, scalarDim_unitsSign.2, one_smul,
    neg_smul, one_smul, show ((1 : ℤˣ)⁻¹ * g) = g by simp,
    show ((-1 : ℤˣ)⁻¹ * g) = -g by simp]
  norm_num [sub_eq_add_neg]

/-- The loop `-g` has the opposite image of the loop `g`. -/
theorem plaquette_thetaSphere_unitsSign_neg (g : ℤˣ) :
    plaquette ℚ thetaSphere thetaOrient thetaBase 0
        (mk ℚ thetaSphere thetaOrient thetaBase (thetaGraph ℚ (-g)).1 (thetaGraph ℚ (-g)).2) =
      -plaquette ℚ thetaSphere thetaOrient thetaBase 0
        (mk ℚ thetaSphere thetaOrient thetaBase (thetaGraph ℚ g).1 (thetaGraph ℚ g).2) := by
  rw [plaquette_thetaSphere_unitsSign, plaquette_thetaSphere_unitsSign, neg_neg, ← smul_neg,
    neg_sub]

/-- Theorem 3.9 (1) of the source in this instance, by the explicit values: the image of a
loop is fixed by the operator. -/
theorem plaquette_thetaSphere_unitsSign_idem (g : ℤˣ) :
    plaquette ℚ thetaSphere thetaOrient thetaBase 0
        (plaquette ℚ thetaSphere thetaOrient thetaBase 0
          (mk ℚ thetaSphere thetaOrient thetaBase (thetaGraph ℚ g).1 (thetaGraph ℚ g).2)) =
      plaquette ℚ thetaSphere thetaOrient thetaBase 0
        (mk ℚ thetaSphere thetaOrient thetaBase (thetaGraph ℚ g).1 (thetaGraph ℚ g).2) := by
  conv_lhs => rw [plaquette_thetaSphere_unitsSign g]
  rw [map_smul, map_sub, plaquette_thetaSphere_unitsSign_neg, sub_neg_eq_add, ← two_smul ℚ,
    smul_smul, inv_mul_cancel₀ (two_ne_zero' ℚ), one_smul]

/-- The operator is not the identity, and it is not zero. -/
theorem plaquette_thetaSphere_unitsSign_nontrivial :
    plaquette ℚ (C := PointedSkel ℚ ℤˣ) thetaSphere thetaOrient thetaBase 0 ≠ LinearMap.id ∧
      plaquette ℚ (C := PointedSkel ℚ ℤˣ) thetaSphere thetaOrient thetaBase 0 ≠ 0 := by
  have : Nontrivial ℤˣ := ⟨⟨1, -1, by decide⟩⟩
  refine ⟨plaquette_thetaSphere_ne_id, fun h0 => ?_⟩
  have h := plaquette_thetaSphere_unitsSign 1
  rw [h0, LinearMap.zero_apply, eq_comm, smul_eq_zero, sub_eq_zero] at h
  rcases h with h | h
  · norm_num at h
  · have h2 := congrArg (fun x => pointedCoeff ℚ thetaSphere thetaOrient thetaBase thetaBase_face
      x fun _ => (1 : ℤˣ)) h
    simp only [pointedCoeff_mk] at h2
    rw [Finset.prod_congr rfl fun f _ => thetaGraph_snd_val (k := ℚ) (1 : ℤˣ) f,
      Finset.prod_congr rfl fun f _ => thetaGraph_snd_val (k := ℚ) (-1 : ℤˣ) f,
      Finset.prod_const_one] at h2
    have hfun : (fun e => ((thetaGraph ℚ (-1 : ℤˣ)).1 e).as) ≠ fun _ : Fin 3 => (1 : ℤˣ) :=
      fun hc => absurd (congrFun hc 0) (show (-1 : ℤˣ) ≠ 1 by decide)
    rw [Finsupp.single_eq_of_ne' hfun] at h2
    exact one_ne_zero ((Finsupp.single_eq_same).symm.trans h2)

end Sign

/-! ### Surfaces -/

section Surface

open BordismPresentation.StringNet
open scoped Manifold

/-- **The operator of a puncture of a surface**: if the cells are drawn on an oriented surface, the
string nets of the surface without the vertices are those of the cells, dual graphs having the
classes of their colours, and the operator of the vertex `p` is the one that adds a loop around the
puncture `p`. -/
theorem exists_isPlaquette_conj {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RigidCategory C] [PivotalCategoryB C] [IsSphericalFusion k C]
    {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
    [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
    {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
    {base : {b : F → D // ∀ f, M.face (b f) = f}} (Δ : CellDecomposition σ M base)
    (o : Orientation M) :
    ∃ Φ : space k C M o base.1 ≃ₗ[k] NetSpace k C σ (Set.range Δ.point)ᶜ,
      (∀ X ψ G, IsDualGraph Δ o X ψ G →
        netClass k σ (Finsupp.single G 1) = Φ (mk k M o base.1 X ψ)) ∧
      ∀ p, IsPlaquette k (Set.range Δ.point) (Δ.point p)
        (Φ.conj (plaquette k (C := C) M o base.1 p)) := by
  obtain ⟨Φ, hΦ⟩ := BordismPresentation.StringNets.exists_realisationEquiv (k := k) (C := C) Δ o
  exact ⟨Φ, hΦ, BordismPresentation.StringNets.isPlaquette_of_realisation Δ o Φ hΦ⟩

end Surface

end PlaquetteSanity

end StringNet
