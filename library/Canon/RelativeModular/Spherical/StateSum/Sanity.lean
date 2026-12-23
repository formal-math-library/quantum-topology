/-
Tests of the state sum of modified 6j-symbols.
-/
import Canon.RelativeModular.Spherical.StateSum
import Canon.Lemmas.FurtherTheory.RelativeModular.BasicData
import Canon.Lemmas.FurtherTheory.RelativeModular.DoubleTriangulation
import Canon.Lemmas.FurtherTheory.RelativeModular.HeisenbergWeight
import Canon.Lemmas.FurtherTheory.RelativeModular.SphericalBasicData
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.FaceDimension
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.ThetaSymmetry
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.VertexFamilies
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSumMoves
import Canon.Lemmas.FurtherTheory.RelativeModular.WeightRepWeight
import Canon.Lemmas.FurtherTheorems.RelativeSpherical.Indicator
import Canon.Lemmas.ModifiedTrace.Pairwise.SixJInvariance
import Canon.Lemmas.FurtherNotions.RelativeSpherical.MarkedLines
import Canon.Lemmas.RelativeModular.Pointed
import Canon.Lemmas.RelativeModular.StateSum.Basic.Representatives
import Canon.Lemmas.RelativeModular.StateSum.Basic.States
import Canon.Lemmas.TensorCat.PointedFiber
import Canon.Lemmas.TensorCat.PointedSymmetric
import Canon.Lemmas.TuraevViro.DoubleSphereOrientation
import Canon.RelativeModular.Spherical.Sanity

/-!
# Tests of the state sum of modified 6j-symbols

The lines indexed by `ℤ × ℤ/2`, in the degree of their first coordinate, have two simple objects in
each degree: `1/2` is a weight on them and `1` is not. The double of a tetrahedron with a cycle of
four edges as link is an H-triangulation of the sphere, positively numbered for the standard
orientation by mirrored numberings; with the admissible colouring by the differences of
`0, 1, 3, 7` it has `64` states, and eight of them have vectors at every face, so the state sum is
`8 β⁴` for a constant weight `β` and a constant modified dimension, whatever the dual bases.

Systems of representatives are compared with the basic data of the source: basic data whose objects
have degrees give a system, and all systems of a category have the same generic members up to
isomorphism.

The theta pairing is computed for every pivotal character.

When the modified dimension respects the partial traces of all endomorphisms, the state sum is kept
by coboundaries and by the moves, as in the source, and that of the 3-sphere is computed. Among the
examples are the weight modules of quantum `sl(2)` and a category in which a face has three dual
vectors.
-/

namespace TuraevViro.StateSumSanity

open CategoryTheory MonoidalCategory StringDiagram TensorCat PivotalCategoryB
open scoped Manifold

noncomputable section

/-! ### Scalars of drawings of lines -/

section Scalars

variable {Γ : Type} [AddCommGroup Γ] (κ : Γ → ℚˣ) (hκ : ∀ u v, κ (u + v) = κ u * κ v)

/-- The lines indexed by a group. -/
abbrev Lines (Γ : Type) [AddCommGroup Γ] : Type := Pointed (trivialBicharacter Γ ℚ)

/-- The pivotal structure of a character on lines. -/
abbrev charPivotal : PivotalCategoryB (Lines Γ) := Pointed.pivotalOfCharacter κ hκ

/-- The scalar of the composite of two rows. -/
theorem scalar_rowAppend : ∀ a b : List (Lines Γ),
    Pointed.scalar (rowAppend a b).hom = 1 ∧ Pointed.scalar (rowAppend a b).inv = 1
  | [], b => by simp [rowAppend]
  | [X], [] => by simp [rowAppend]
  | [X], Y :: b => by simp [rowAppend]
  | X :: Y :: a, b => by
    have h := scalar_rowAppend (Y :: a) b
    simp [rowAppend, h.1, h.2]

/-- An equality of objects has the scalar one. -/
theorem scalar_eqToIso {A B : Lines Γ} (h : A = B) :
    Pointed.scalar (eqToIso h).hom = 1 ∧ Pointed.scalar (eqToIso h).inv = 1 := by
  subst h
  simp

/-- An equality of objects followed by the splitting of a row has the scalar one. -/
theorem scalar_appendIso {A : Lines Γ} (l m : List (Lines Γ)) (h : A = rowObj (l ++ m)) :
    Pointed.scalar (eqToIso h ≪≫ rowAppend l m).hom = 1 ∧
      Pointed.scalar (eqToIso h ≪≫ rowAppend l m).inv = 1 := by
  subst h
  simp [scalar_rowAppend]

section Drawings

variable {P : Type} (K : P → SignedCoupon (id : Lines Γ → Lines Γ)) [PivotalCategoryB (Lines Γ)]

/-- A layer has the scalar of its piece. -/
theorem scalar_drawingLayer (p : List (Lines Γ × Bool)) (x : DrawingPiece id P)
    (q a b : List (Lines Γ × Bool)) (ha : p ++ (pieceDom K x ++ q) = a)
    (hb : p ++ (pieceCod K x ++ q) = b) :
    Pointed.scalar ((denote K).map (drawingLayer K p x q a b ha hb)) =
      Pointed.scalar (PlanarPiece.value (toPlanarPiece K x)) := by
  have hconj : ∀ {A B A' B' : Lines Γ} (h : A = A') (f : A' ⟶ B') (h' : B' = B),
      Pointed.scalar (eqToHom h ≫ f ≫ eqToHom h') = Pointed.scalar f := fun h f h' => by
    subst h h'
    simp
  have hlayer : ∀ l : List (Lines Γ) × PlanarPiece (Lines Γ) × List (Lines Γ),
      Pointed.scalar (layerValue PlanarPiece.value l) =
        Pointed.scalar (PlanarPiece.value l.2.1) := fun l => by
    simp [layerValue, scalar_rowAppend]
  exact (congrArg Pointed.scalar (Paths.lift_toPath _ _)).trans ((hconj _ _ _).trans (hlayer _))

/-- The scalar of a composite of drawings. -/
theorem scalar_denote_comp {a b c : Drawings K} (f : a ⟶ b) (g : b ⟶ c) :
    Pointed.scalar ((denote K).map (f ≫ g)) =
      Pointed.scalar ((denote K).map f) * Pointed.scalar ((denote K).map g) := by
  rw [Functor.map_comp]
  exact Pointed.scalar_comp _ _

/-- The scalar of a layer followed by a drawing. -/
theorem scalar_layer_comp (p : List (Lines Γ × Bool)) (x : DrawingPiece id P)
    (q a b : List (Lines Γ × Bool)) (ha : p ++ (pieceDom K x ++ q) = a)
    (hb : p ++ (pieceCod K x ++ q) = b) {c : Drawings K} (g : drawingRow K b ⟶ c) {s t : ℚ}
    (hs : Pointed.scalar (PlanarPiece.value (toPlanarPiece K x)) = s)
    (ht : Pointed.scalar ((denote K).map g) = t) :
    Pointed.scalar ((denote K).map (drawingLayer K p x q a b ha hb ≫ g)) = s * t := by
  rw [Functor.map_comp]
  erw [Pointed.scalar_comp, scalar_drawingLayer, hs, ht]

/-- Strands on the left do not change the scalar. -/
theorem scalar_leftStrands (p : List (Lines Γ × Bool)) {a b : Drawings K} (f : a ⟶ b) :
    Pointed.scalar ((denote K).map ((leftStrands p).map f)) =
      Pointed.scalar ((denote K).map f) := by
  rw [denote_map_leftStrands, Pointed.scalar_comp, Pointed.scalar_comp]
  simp only [leftObjIso]
  erw [(scalar_appendIso _ _ _).1, (scalar_appendIso _ _ _).2]
  simp

/-- Strands on the right do not change the scalar. -/
theorem scalar_rightStrands (p : List (Lines Γ × Bool)) {a b : Drawings K} (f : a ⟶ b) :
    Pointed.scalar ((denote K).map ((rightStrands p).map f)) =
      Pointed.scalar ((denote K).map f) := by
  rw [denote_map_rightStrands, Pointed.scalar_comp, Pointed.scalar_comp]
  simp only [rightObjIso]
  erw [(scalar_appendIso _ _ _).1, (scalar_appendIso _ _ _).2]
  simp

end Drawings

/-- The factor of a highest point whose left end is `e`. -/
abbrev turnFactor (e : Lines Γ × Bool) : ℚ :=
  bif e.2 then ((κ e.1.deg : ℚˣ) : ℚ) else 1

/-- The scalar of a highest point. -/
theorem scalar_cap (e : Lines Γ × Bool) :
    letI := charPivotal κ hκ
    Pointed.scalar (PlanarPiece.value
      (toPlanarPiece (graphCoupons (Lines Γ)) (.inr (.inl (e.1, e.2, true))))) =
      turnFactor κ e := by
  let _ := charPivotal κ hκ
  obtain ⟨x, _ | _⟩ := e
  · rfl
  · exact mul_one _

/-- The number of a cut drawing: `d` of the colour, times the scalars of the two halves, times
the factors of the two closed parts of the row. -/
theorem cutValue_eq :
    letI := charPivotal κ hκ
    ∀ (d : Lines Γ → ℚ) (P : MarkedDrawing (Lines Γ)), P.cutValue ℚ d = d P.edge.1 *
      (Pointed.scalar ((denote (graphCoupons (Lines Γ))).map P.upper) *
        Pointed.scalar ((denote (graphCoupons (Lines Γ))).map P.lower) *
        ((κ (rowObj (endRow id P.after)).deg : ℚˣ) : ℚ) *
        (((κ (rowObj (endRow id P.before)).deg)⁻¹ : ℚˣ) : ℚ)) := by
  let _ := charPivotal κ hκ
  intro d P
  rw [MarkedDrawing.cutValue, Pointed.eq_scalar_smul_id P.cutEnd,
    TensorCat.endScalar_smul_id ℚ (Pointed.id_ne_zero _), MarkedDrawing.cutEnd,
    partialTracePlus_eq_ptrRight, partialTraceMinus_eq_ptrLeft]
  congr 1
  simp [ptrRight, ptrLeft, Pivotal.rightPartialTrace, Pivotal.leftPartialTrace,
    leftDualPairing_evaluation, leftDualPairing_coevaluation, MarkedDrawing.rowIso,
    scalar_rowAppend]
  erw [(scalar_eqToIso _).1, (scalar_eqToIso _).2]
  · ring
  all_goals exact (congrArg rowObj List.map_append).symm

/-- Value. The theta pairing of lines is `d` of the first colour times both vectors times the
factors of the three turning points and of the closed strand. -/
theorem thetaPairing_lines :
    letI := charPivotal κ hκ
    ∀ (I₀ : ObjectProperty (Lines Γ)) (d : Lines Γ → ℚ) (e₁ e₂ e₃ : Lines Γ × Bool)
      (x : 𝟙_ (Lines Γ) ⟶ rowObj (endRow id [e₁, e₂, e₃]))
      (y : 𝟙_ (Lines Γ) ⟶ rowObj (endRow id [flipEnd e₃, flipEnd e₂, flipEnd e₁])), I₀ e₁.1 →
      thetaPairing ℚ I₀ d x y = d e₁.1 * (Pointed.scalar x * Pointed.scalar y *
        (turnFactor κ e₁ * turnFactor κ e₂ * turnFactor κ e₃ *
          ((κ (signedEnd id (flipEnd e₁)).deg : ℚˣ) : ℚ))) := by
  let _ := charPivotal κ hκ
  intro I₀ d e₁ e₂ e₃ x y hI
  have h0 : κ 0 = 1 := mul_eq_left.1 ((hκ 0 0).symm.trans (by rw [add_zero]))
  have hlow : Pointed.scalar ((denote (graphCoupons (Lines Γ))).map
      (thetaGraph e₁ e₂ e₃ x y).lower) =
      Pointed.scalar x * (Pointed.scalar y * (turnFactor κ e₃ * turnFactor κ e₂)) := by
    dsimp only [thetaGraph]
    refine scalar_layer_comp (graphCoupons (Lines Γ)) _ _ _ _ _ _ _ _ rfl ?_
    refine scalar_layer_comp (graphCoupons (Lines Γ)) _ _ _ _ _ _ _ _ rfl ?_
    refine scalar_layer_comp (graphCoupons (Lines Γ)) _ _ _ _ _ _ _ _ (scalar_cap κ hκ e₃) ?_
    exact (scalar_drawingLayer (graphCoupons (Lines Γ)) _ _ _ _ _ _ _).trans (scalar_cap κ hκ e₂)
  have hup : Pointed.scalar ((denote (graphCoupons (Lines Γ))).map
      (thetaGraph e₁ e₂ e₃ x y).upper) = turnFactor κ e₁ := by
    dsimp only [thetaGraph]
    exact (scalar_drawingLayer (graphCoupons (Lines Γ)) _ _ _ _ _ _ _).trans (scalar_cap κ hκ e₁)
  rw [thetaPairing, if_pos hI, cutValue_eq κ hκ, hlow, hup]
  simp [thetaGraph, rowObj, h0]
  left
  ring

/-- Value. Turning a vertex of lines multiplies by the pivotal factor of the end carried round,
inverted when that end is the line itself. -/
theorem scalar_turnEnds_char :
    letI := charPivotal κ hκ
    ∀ (e₁ e₂ e₃ : Lines Γ × Bool) (x : 𝟙_ (Lines Γ) ⟶ rowObj (endRow id [e₁, e₂, e₃])),
      Pointed.scalar (turnEnds x) = Pointed.scalar x *
        bif e₁.2 then ((κ e₁.1.deg : ℚˣ) : ℚ)⁻¹ else ((κ e₁.1.deg : ℚˣ) : ℚ) := by
  let _ := charPivotal κ hκ
  intro e₁ e₂ e₃ x
  have hturn : ∀ (V : Lines Γ) (b : Bool),
      Pointed.scalar ((denote (graphCoupons (Lines Γ))).map
        (cupLeft (graphCoupons (Lines Γ)) V b)) =
          (bif b then ((κ V.deg : ℚˣ) : ℚ)⁻¹ else 1) ∧
        Pointed.scalar ((denote (graphCoupons (Lines Γ))).map
          (capLeft (graphCoupons (Lines Γ)) V b)) = turnFactor κ (V, !b) := fun V b => by
    refine ⟨?_, (scalar_drawingLayer _ _ _ _ _ _ _ _).trans (scalar_cap κ hκ (V, !b))⟩
    refine (scalar_drawingLayer _ _ _ _ _ _ _ _).trans ?_
    cases b
    · rfl
    · exact (one_mul _).trans (Units.val_inv_eq_inv_val _)
  unfold turnEnds bendVertex
  erw [scalar_denote_comp, scalar_denote_comp, scalar_leftStrands, scalar_rightStrands,
    scalar_rightStrands, denote_map_vertexLayer, (hturn _ _).1, (hturn _ _).2]
  obtain ⟨V, _ | _⟩ := e₁ <;> simp [turnFactor, mul_comm] <;> rfl

end Scalars

/-! ### Two lines in each degree -/

open RelativeModular FurtherNotions.RelativeSpherical

/-- The lines indexed by `ℤ × ℤ/2`. -/
abbrev Line : Type := Lines (ℤ × ZMod 2)

/-- The trivial pivotal character. -/
abbrev oneChar : ℤ × ZMod 2 → ℚˣ := fun _ => 1

/-- The pivotal structure of the trivial character. -/
abbrev onePivotal : PivotalCategoryB Line := charPivotal oneChar fun _ _ => (one_mul 1).symm

attribute [local instance] onePivotal

/-- The lines of degree `g`: those whose first coordinate is `g`. -/
abbrev degree (g : ℤ) : ObjectProperty Line := fun x => x.deg.1 = g

/-- The two lines of degree `g`. -/
abbrev lineOf (g : ℤ) : ZMod 2 ↪ Line :=
  ⟨fun z => ⟨(g, z)⟩, fun _ _ h => congrArg (fun x : Line => x.deg.2) h⟩

/-- Degrees that are small and symmetric as `X`. -/
theorem isSmallSymmetric_zero : IsSmallSymmetric ({0} : Set ℤ) :=
  isSmallSymmetric_of_finite (Set.finite_singleton 0) (by simp)

/-- Example. The lines are relative spherical for every small symmetric `X`, with a constant as
modified dimension. -/
theorem isRelativeSpherical_line {X : Set ℤ} (hX : IsSmallSymmetric X) {δ : ℚ} (hδ : δ ≠ 0) :
    IsRelativeSpherical ℚ degree X fun _ => δ := by
  have h := isRelativeSpherical_lines (κ := oneChar) (fun _ _ => (one_mul 1).symm)
    (fun _ => one_mul 1) (AddMonoidHom.fst ℤ (ZMod 2)) hX (fun g _ => ?_) hδ
  · simpa using h.toIsRelativeSpherical
  · exact ((Set.finite_singleton g).prod (Set.toFinite Set.univ)).subset fun _ h => ⟨h, trivial⟩

/-- Example. Both lines of every degree are a system of representatives. -/
def lineReps {X : Set ℤ} (hX : IsSmallSymmetric X) : RepresentativeSystem ℚ degree X where
  exists_isRelativeSpherical := ⟨_, isRelativeSpherical_line hX one_ne_zero⟩
  reps g := Set.range (lineOf g)
  mem_degree g V hV := by
    obtain ⟨z, rfl⟩ := hV
    rfl
  isSimple _ _ _ := Pointed.isSimple _
  hom_eq_zero _ V _ W _ hne f := Pointed.eq_zero_of_deg_ne f fun h => hne (by
    cases V
    cases W
    exact congrArg (fun x => (⟨x⟩ : Line)) h)
  exists_dual g V hV := by
    obtain ⟨z, rfl⟩ := hV
    exact ⟨lineOf (-g) (-z), ⟨_, rfl⟩, ⟨Pointed.isoOfUnit 1 rfl⟩⟩
  finite g _ := Set.finite_range _
  exists_decomposition g _ V hV := by
    obtain ⟨c, hc, hl⟩ := Pointed.exists_bicone_self V
    exact ⟨1, fun _ => V, c, hc, hl, fun _ => ⟨V.deg.2, by
      obtain ⟨v⟩ := V
      obtain rfl : v.1 = g := hV
      rfl⟩⟩

/-- Value. In a generic degree every system has these two lines and no others. -/
theorem reps_eq {X : Set ℤ} (A : RepresentativeSystem ℚ degree X) {g : ℤ} (hg : g ∉ X) :
    A.reps g = Set.range (lineOf g) := by
  ext ⟨v⟩
  constructor
  · intro hV
    obtain rfl : v.1 = g := (A.mem g _ hV).1
    exact ⟨v.2, rfl⟩
  · intro hV
    obtain ⟨z, hz⟩ := hV
    obtain ⟨⟨w⟩, hW, ⟨e⟩⟩ := A.exists_iso g hg (lineOf g z) rfl (Pointed.isSimple _)
    rw [hz] at e
    obtain rfl : v = w := Pointed.deg_eq_of_iso e
    exact hW

/-- Value. In every degree, also one of `X`, the members have that degree. -/
theorem deg_of_mem_reps {X : Set ℤ} (A : RepresentativeSystem ℚ degree X) {g : ℤ} {V : Line}
    (h : V ∈ A.reps g) : V.deg.1 = g :=
  (A.mem g V h).1

/-- Value. For every pivotal character and every additive degree of the lines, a system has with a
line of degree `g` the dual line in degree `-g`, also inside `X`. -/
theorem neg_mem_reps {Γ G : Type} [AddCommGroup Γ] [AddCommGroup G] {κ : Γ → ℚˣ}
    (hκ : ∀ u v, κ (u + v) = κ u * κ v) (π : Γ →+ G) {X : Set G} :
    letI := charPivotal κ hκ
    ∀ (A : RepresentativeSystem ℚ (fun g (x : Lines Γ) => π x.deg = g) X) {g : G} {a : Γ},
      (⟨a⟩ : Lines Γ) ∈ A.reps g → (⟨-a⟩ : Lines Γ) ∈ A.reps (-g) := by
  let _ := charPivotal κ hκ
  intro A g a h
  obtain ⟨⟨w⟩, hW, ⟨e⟩⟩ := A.exists_dual g _ h
  obtain rfl : -a = w := Pointed.deg_eq_of_iso e
  exact hW

/-- Example. The lines have such a system. -/
theorem nonempty_lineSystem : Nonempty (RepresentativeSystem ℚ degree {0}) :=
  ⟨lineReps isSmallSymmetric_zero⟩

/-- The finite set of the members of a generic degree. -/
theorem toFinset_reps (A : RepresentativeSystem ℚ degree {0}) {g : ℤ} (hg : g ∉ ({0} : Set ℤ)) :
    (A.finite g hg).toFinset = Finset.univ.map (lineOf g) := by
  ext V
  simp [reps_eq A hg]

/-- The sum of the law of a weight, on the lines. -/
theorem fusion_sum (b : Line → ℚ) (g₁ g₂ : ℤ) (z : ZMod 2) :
    (∑ V₁ ∈ Finset.univ.map (lineOf g₁), ∑ V₂ ∈ Finset.univ.map (lineOf g₂),
      b V₁ * b V₂ * (Module.finrank ℚ (lineOf (g₁ + g₂) z ⟶ V₁ ⊗ V₂) : ℚ)) =
      b (lineOf g₁ 0) * b (lineOf g₂ z) + b (lineOf g₁ 1) * b (lineOf g₂ (z + 1)) := by
  simp only [Finset.sum_map, Pointed.finrank_hom, Pointed.deg_tensorObj]
  have h2 : ∀ F : ZMod 2 → ℚ, ∑ x, F x = F 0 + F 1 := fun F => Fin.sum_univ_two F
  rw [h2, h2, h2]
  have hd : ∀ (g : ℤ) (w : ZMod 2), (lineOf g w).deg = (g, w) := fun _ _ => rfl
  simp only [hd, Prod.mk_add_mk, Prod.mk.injEq, true_and]
  obtain rfl | rfl : z = 0 ∨ z = 1 := (by decide : ∀ w : ZMod 2, w = 0 ∨ w = 1) z
  · simp [show (1 : ZMod 2) + 1 = 0 from rfl]
  · simp [show (1 : ZMod 2) + 1 = 0 from rfl]

/-- Example. One half, the inverse of the number of lines in a degree, is a weight. -/
theorem isStateSumWeight_half :
    IsStateSumWeight ℚ degree {0} fun _ : Line => (1 : ℚ) / 2 where
  eq_of_iso _ _ _ _ := rfl
  rightDual _ _ := rfl
  fusion A g₁ g₂ h₁ h₂ h V hV := by
    rw [reps_eq A h] at hV
    obtain ⟨z, rfl⟩ := hV
    rw [toFinset_reps A h₁, toFinset_reps A h₂, fusion_sum]
    norm_num

/-- Non-example. The constant one is not a weight: a line is in two products of generic lines. -/
theorem not_isStateSumWeight_one :
    ¬IsStateSumWeight ℚ degree {0} fun _ : Line => (1 : ℚ) := by
  intro h
  let A := lineReps isSmallSymmetric_zero
  have h' := h.fusion A 1 1 (by simp) (by simp) (by simp) (lineOf (1 + 1) 0) ⟨0, rfl⟩
  rw [toFinset_reps A (g := 1) (by simp), fusion_sum] at h'
  norm_num at h'

/-- Non-example. The function `2 ^ n / 2` in the degree `n` satisfies the law but is not invariant
under duality. -/
theorem not_isStateSumWeight_two_pow :
    ¬IsStateSumWeight ℚ degree {0} fun x : Line => (2 : ℚ) ^ x.deg.1 / 2 := by
  intro h
  have h' : (2 : ℚ) ^ (-1 : ℤ) / 2 = 2 ^ (1 : ℤ) / 2 :=
    h.rightDual (lineOf 1 0) ⟨Pointed.isSimple _, 1, by simp, rfl⟩
  norm_num at h'

/-- Value. Only the values on the generic simple objects matter: changed on the degree zero, one
half is still a weight. -/
theorem isStateSumWeight_off :
    IsStateSumWeight ℚ degree {0}
      fun x : Line => if x.deg.1 = 0 then (5 : ℚ) else 1 / 2 where
  eq_of_iso V W _ e := by rw [Pointed.deg_eq_of_iso e]
  rightDual V _ := by simp
  fusion A g₁ g₂ h₁ h₂ h V hV := by
    rw [reps_eq A h] at hV
    obtain ⟨z, rfl⟩ := hV
    rw [toFinset_reps A h₁, toFinset_reps A h₂, fusion_sum]
    have hd : ∀ g (w : ZMod 2), (lineOf g w).deg.1 = g := fun _ _ => rfl
    simp only [Set.mem_singleton_iff] at h h₁ h₂
    simp only [hd, if_neg h, if_neg h₁, if_neg h₂]
    norm_num

/-- Non-example. For the lines indexed by `ℤ × ℤ`, in the degree of their first coordinate, there is
no system of representatives: a generic degree has infinitely many lines. -/
theorem isEmpty_representativeSystem :
    letI := charPivotal (Γ := ℤ × ℤ) (fun _ => 1) fun _ _ => (one_mul 1).symm
    IsEmpty (RepresentativeSystem ℚ (fun g (x : Lines (ℤ × ℤ)) => x.deg.1 = g) {0}) := by
  let _ := charPivotal (Γ := ℤ × ℤ) (fun _ => 1) fun _ _ => (one_mul 1).symm
  refine ⟨fun A => ?_⟩
  have h1 : (1 : ℤ) ∉ ({0} : Set ℤ) := by simp
  refine Set.infinite_univ (α := ℤ) (((A.finite 1 h1).image fun x => x.deg.2).subset fun n _ => ?_)
  obtain ⟨W, hW, ⟨e⟩⟩ := A.exists_iso 1 h1 ⟨(1, n)⟩ rfl (Pointed.isSimple _)
  exact ⟨W, hW, (congrArg Prod.snd (Pointed.deg_eq_of_iso e)).symm⟩

/-- Non-example. For `X = {1}`, which is not symmetric, the same lines have no system. -/
theorem isEmpty_system_one : IsEmpty (RepresentativeSystem ℚ degree {1}) := by
  refine ⟨fun A => ?_⟩
  obtain ⟨_, h⟩ := A.exists_isRelativeSpherical
  have h' : (-1 : ℤ) ∈ ({1} : Set ℤ) := by
    rw [← h.small.1]
    simp
  norm_num at h'

/-- Example. In a degree of `X` there may be infinitely many members: here all lines have degree
zero. -/
theorem exists_infinite_reps :
    ∃ A : RepresentativeSystem ℚ (fun g : ℤ => (fun _ => 0 = g : ObjectProperty Line)) {0},
      (A.reps 0).Infinite :=
  ⟨{ exists_isRelativeSpherical := ⟨fun _ => 1, by
       simpa using (isRelativeSpherical_lines (κ := oneChar) (fun _ _ => (one_mul 1).symm)
         (fun _ => one_mul 1) (0 : ℤ × ZMod 2 →+ ℤ) isSmallSymmetric_zero
         (fun g hg => Set.finite_empty.subset fun _ h => hg h.symm)
         one_ne_zero).toIsRelativeSpherical⟩
     reps := fun g => {_V | 0 = g}
     mem_degree := fun _ _ hg => hg
     isSimple := fun _ _ _ => Pointed.isSimple _
     hom_eq_zero := fun _ V _ W _ hne f => Pointed.eq_zero_of_deg_ne f fun h => hne (by
       cases V
       cases W
       exact congrArg (fun x => (⟨x⟩ : Line)) h)
     exists_dual := fun g V hg => ⟨(Vᘁ : Line), by
       change 0 = -g
       rw [← show 0 = g from hg, neg_zero], ⟨Iso.refl _⟩⟩
     finite := fun _ hg => Set.finite_empty.subset fun _ h => hg h.symm
     exists_decomposition := fun _ hg _ h => absurd h.symm hg },
    Set.infinite_of_injective_forall_mem (f := fun n : ℤ => (⟨(n, 0)⟩ : Line))
      (fun _ _ h => congrArg (fun x : Line => x.deg.1) h) fun _ => rfl⟩

/-! ### Isomorphic simple objects -/

/-- The parity of a marked line. -/
abbrev markedParity (g : ZMod 2) : ObjectProperty MarkedLine := fun x => x.1 = g

/-- Example. The lines indexed by `ℤ/2`, each in two copies, have a system. -/
theorem nonempty_markedSystem : Nonempty (RepresentativeSystem ℚ markedParity ∅) :=
  (MarkedLine.isRelativeSpherical (AddMonoidHom.id (ZMod 2))).nonempty_representativeSystem

/-- Value. Of isomorphic simple objects a system has one: with two copies of each line every system
still has one object of each parity. -/
theorem ncard_reps_marked (A : RepresentativeSystem ℚ markedParity ∅) (g : ZMod 2) :
    (A.reps g).ncard = 1 := by
  obtain ⟨W, hW, -⟩ := A.exists_iso g (Set.notMem_empty g) (MarkedLine.mk g 0) rfl
    (MarkedLine.isSimple _)
  refine Set.ncard_eq_one.2 ⟨W, Set.eq_singleton_iff_unique_mem.2 ⟨hW, fun V hV => ?_⟩⟩
  exact A.eq_of_iso g V hV W hW (MarkedLine.isoOfEq ((A.mem g V hV).1.trans (A.mem g W hW).1.symm))

/-- Non-example. A function that tells isomorphic objects apart is not a weight, even where it
satisfies the law and is invariant under duality. Here all lines have one degree, and one of the two
copies of the odd line has the value `-1/2`. -/
theorem not_isStateSumWeight_mark :
    ¬IsStateSumWeight ℚ (fun (_ : Unit) (_ : MarkedLine) => True) ∅
      fun x => if x.1 = 1 ∧ x.2 = 1 then (-1 : ℚ) / 2 else 1 / 2 := by
  intro h
  have h' := h.eq_of_iso (MarkedLine.mk 1 0) (MarkedLine.mk 1 1)
    ⟨MarkedLine.isSimple _, (), Set.notMem_empty _, trivial⟩ (MarkedLine.isoOfEq rfl)
  rw [if_neg (by decide), if_pos (by decide)] at h'
  norm_num at h'

/-! ### The double of a tetrahedron with a cycle of edges -/

/-- The space of the double of a tetrahedron: the sphere. -/
abbrev Space : Type := DoubleSphere.Carrier

/-- The double of a tetrahedron. -/
abbrev tri : GluedTetrahedra Space := DoubleSphere.triangulation

/-- The coordinates of a point of the double. -/
def coords (p : Space) : Fin 4 → ℝ :=
  Quot.lift (fun p => (p.2 : Fin 4 → ℝ)) (fun _ _ ⟨_, _, _, _, h⟩ => h.symm) (tri.homeo.symm p)

theorem coords_tetrahedronMap (t : tri.Tet) (x : truncatedTetrahedron (tri.ideal t)) :
    coords (tri.tetrahedronMap t x) = x := by
  exact (congrArg (Quot.lift (fun p : Σ _ : Bool, truncatedTetrahedron fun _ : Fin 4 => False =>
    (p.2 : Fin 4 → ℝ)) _) (tri.homeo.symm_apply_apply (Quot.mk _ ⟨t, x⟩))).trans rfl

/-- The two vertices of an edge of the double. -/
def edgePair : tri.Edge ≃ TetEdge where
  toFun := Quot.lift (fun x : Bool × TetEdge => x.2) fun _ _ ⟨_, _, _, _, h⟩ =>
    Subtype.ext (h.trans Finset.image_id).symm
  invFun s := tri.edge false s
  left_inv e := by
    induction e using Quot.ind with
    | _ x =>
      obtain ⟨_ | _, s⟩ := x
      · rfl
      · obtain ⟨f, hf⟩ : ∃ f : Fin 4, f ∉ s.1 := by revert s; decide
        exact Quot.sound ⟨f, rfl, hf, rfl, Finset.image_id.symm⟩
  right_inv _ := rfl

/-- The cycle `0 1 2 3`: the edges whose vertices have different parity. -/
abbrev InCycle (s : TetEdge) : Prop := (∑ a ∈ s.1, a.val) % 2 = 1

/-- The edges of the link. -/
abbrev cycleEdges : Set tri.Edge := {e | InCycle (edgePair e)}

/-- The set of points of the link. -/
abbrev cycleSet : Set Space := ⋃ e ∈ cycleEdges, tri.edgeSet e

/-- Example. The double of a tetrahedron with the cycle of four edges is an H-triangulation. -/
abbrev hTri : HTriangulation Space cycleSet where
  tri := tri
  quasiRegular := ⟨fun _ _ h => h, fun t x y h => Subtype.ext <| by
    simpa only [coords_tetrahedronMap] using congrArg coords h⟩
  linkEdges := cycleEdges
  union_edges := rfl
  two_edges t a x hx := by
    have hset : {e ∈ cycleEdges | tri.tetrahedronMap t x ∈ tri.edgeSet e} =
        ↑((Finset.univ.filter fun s : TetEdge => InCycle s ∧ a ∈ s.1).map
          edgePair.symm.toEmbedding) := by
      ext e
      simp only [Set.mem_ofPred_eq, Finset.coe_map, Set.mem_image, Finset.coe_filter,
        Finset.mem_univ, true_and, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨he, t', s, y, rfl, hy, hxy⟩
        refine ⟨s, ⟨he, by_contra fun ha => ?_⟩, edgePair.symm_apply_apply (tri.edge t' s)⟩
        have h := congrFun (congrArg coords hxy) a
        rw [coords_tetrahedronMap, coords_tetrahedronMap, hx, hy a ha, Pi.single_eq_same] at h
        exact zero_ne_one h
      · rintro ⟨s, ⟨hs, ha⟩, rfl⟩
        refine ⟨by simpa using hs, t, s, x, ?_, fun b hb => ?_, rfl⟩
        · exact (edgePair.symm_apply_apply _).symm
        · rw [hx, Pi.single_eq_of_ne]
          exact fun h => hb (h ▸ ha)
    rw [hset, Set.ncard_coe_finset, Finset.card_map]
    clear hset hx x t
    revert a
    decide

/-- The potential of the colouring. -/
abbrev potential : Fin 4 → ℤ := ![0, 1, 3, 7]

/-- The colouring by the differences of the potential. -/
abbrev colouring : hTri.Colouring ℤ where
  value _ a b := potential b - potential a
  value_perm _ _ _ _ _ := rfl
  value_add _ _ _ _ := by ring

/-- Example. The colouring avoids the degree zero. -/
theorem colouring_isAdmissible : colouring.IsAdmissible ({0} : Set ℤ) := fun t a b h => by
  have key : ∀ a b : Fin 4, a ≠ b → potential b - potential a ≠ 0 := by decide
  simpa [colouring] using key a b h

/-- Non-example. It takes the value one on the edge from the first vertex to the second. -/
theorem colouring_not_isAdmissible : ¬colouring.IsAdmissible ({1} : Set ℤ) :=
  fun h => h false 0 1 (by decide) rfl

/-- Non-example. Its value three, on an edge that does not lie on the link, counts as well. -/
theorem colouring_not_isAdmissible_three : ¬colouring.IsAdmissible ({3} : Set ℤ) :=
  fun h => h false 0 2 (by decide) rfl

/-- Non-example. An edge counts in both directions: from the second vertex to the first its value is
minus one. -/
theorem colouring_not_isAdmissible_neg : ¬colouring.IsAdmissible ({-1} : Set ℤ) :=
  fun h => h false 1 0 (by decide) rfl

/-- The edges directed to their larger vertices. -/
abbrev upward : hTri.EdgeDirection where
  forward _ a b := decide (a < b)
  forward_self _ a := by simp
  forward_swap _ a b h := by
    rcases lt_or_gt_of_ne h with h' | h' <;> simp [h', h'.not_gt]
  forward_perm _ _ _ _ _ := rfl

/-- Value. Every direction is the same on the two tetrahedra, and opposite on an edge read
backwards. -/
theorem forward_values (ε : hTri.EdgeDirection) :
    ε.forward true 0 1 = ε.forward false 0 1 ∧ ε.forward false 1 0 = !ε.forward false 0 1 :=
  ⟨ε.forward_perm (2 : Fin 4) 0 1 (by decide : (0 : Fin 4) ≠ 2) (by decide : (1 : Fin 4) ≠ 2),
    ε.forward_swap false 0 1 (by decide)⟩

/-- Property. A direction of the double is given by its values on one tetrahedron. -/
theorem forward_determined (ε ε' : hTri.EdgeDirection)
    (h : ∀ a b, ε.forward false a b = ε'.forward false a b) :
    ∀ t a b, ε.forward t a b = ε'.forward t a b := by
  rintro (_ | _) a b
  · exact h a b
  · obtain ⟨f, hfa, hfb⟩ : ∃ f : Fin 4, a ≠ f ∧ b ≠ f := by revert a b; decide
    exact (ε.forward_perm f a b hfa hfb).trans ((h a b).trans (ε'.forward_perm f a b hfa hfb).symm)

/-- Value. A vertex is joined to no edge with itself. -/
theorem forward_self_false (ε : hTri.EdgeDirection) : ε.forward false 0 0 = false :=
  ε.forward_self false 0

/-- Non-example. Directing all edges of a tetrahedron both ways is not allowed. -/
theorem not_exists_both_ways :
    ¬∃ ε : hTri.EdgeDirection, ε.forward false 0 1 = true ∧ ε.forward false 1 0 = true := by
  rintro ⟨ε, h1, h2⟩
  rw [(forward_values ε).2, h1] at h2
  exact Bool.false_ne_true h2

/-! ### Scalars for the trivial character -/

/-- With the trivial character a bent vertex keeps the scalar. -/
theorem scalar_bend (V : Line) (b : Bool) (l : List (Line × Bool))
    (ψ : 𝟙_ Line ⟶ rowObj (endRow id ((V, b) :: l))) :
    Pointed.scalar ((denote (graphCoupons Line)).map (bendVertex (graphCoupons Line) V b l ψ)) =
      Pointed.scalar ψ := by
  have hturn : ∀ (V : Line) (b : Bool),
      Pointed.scalar ((denote (graphCoupons Line)).map (cupLeft (graphCoupons Line) V b)) = 1 ∧
        Pointed.scalar ((denote (graphCoupons Line)).map (capLeft (graphCoupons Line) V b)) = 1 :=
    fun V b => by
      constructor <;> refine (scalar_drawingLayer (graphCoupons Line) _ _ _ _ _ _ _).trans ?_ <;>
        cases b <;> first | rfl | exact mul_one _
  unfold bendVertex
  erw [scalar_denote_comp, scalar_denote_comp, scalar_leftStrands, scalar_rightStrands,
    scalar_rightStrands, denote_map_vertexLayer, (hturn _ _).1, (hturn _ _).2]
  simp
  rfl

/-- With the trivial character the cyclic isomorphism keeps the scalar. -/
theorem scalar_cyclicMap (L : TetrahedralLabelling Line) (τ : alternatingGroup (Fin 4))
    (φ : L.multiplicitySpace τ) : Pointed.scalar (L.cyclicMap τ φ) = Pointed.scalar φ :=
  scalar_bend _ _ _ φ

/-- With the trivial character turning a vertex keeps the scalar. -/
theorem scalar_turnEnds {e₁ e₂ e₃ : Line × Bool}
    (x : 𝟙_ Line ⟶ rowObj (endRow id [e₁, e₂, e₃])) :
    Pointed.scalar (turnEnds x) = Pointed.scalar x :=
  scalar_bend e₁.1 e₁.2 [e₂, e₃] x

/-- Value. Where only the second or only the third colour lies in `I₀` the pairing weights with
`d` of that colour, not of the first. -/
theorem thetaPairing_turned (I₀ : ObjectProperty Line) (d : Line → ℚ) (e₁ e₂ e₃ : Line × Bool)
    (x : 𝟙_ Line ⟶ rowObj (endRow id [e₁, e₂, e₃]))
    (y : 𝟙_ Line ⟶ rowObj (endRow id [flipEnd e₃, flipEnd e₂, flipEnd e₁])) (h₁ : ¬I₀ e₁.1) :
    (I₀ e₂.1 → thetaPairing ℚ I₀ d x y = d e₂.1 * (Pointed.scalar x * Pointed.scalar y)) ∧
      (¬I₀ e₂.1 → I₀ e₃.1 →
        thetaPairing ℚ I₀ d x y = d e₃.1 * (Pointed.scalar x * Pointed.scalar y)) := by
  have hcut : ∀ (f₁ f₂ f₃ : Line × Bool) (u : 𝟙_ Line ⟶ rowObj (endRow id [f₁, f₂, f₃]))
      (v : 𝟙_ Line ⟶ rowObj (endRow id [flipEnd f₃, flipEnd f₂, flipEnd f₁])),
      (thetaGraph f₁ f₂ f₃ u v).cutValue ℚ d =
        d f₁.1 * (Pointed.scalar u * Pointed.scalar v) := fun f₁ f₂ f₃ u v => by
    have h := thetaPairing_lines oneChar (fun _ _ => (one_mul 1).symm) (fun _ => True) d
      f₁ f₂ f₃ u v trivial
    rw [thetaPairing, if_pos trivial] at h
    simpa [turnFactor] using h
  refine ⟨fun h₂ => ?_, fun h₂ _ => ?_⟩
  · rw [thetaPairing, if_neg h₁, if_pos h₂, hcut, scalar_turnEnds, scalar_turnEnds,
      scalar_turnEnds]
  · rw [thetaPairing, if_neg h₁, if_neg h₂, hcut, scalar_turnEnds, scalar_turnEnds,
      scalar_turnEnds]

set_option maxHeartbeats 1000000 in
/-- With the trivial character the symbol is `d` of the colour cut times the four vectors. -/
theorem modifiedSixJ_lines (L : TetrahedralLabelling Line) {I₀ : ObjectProperty Line}
    (hI : I₀ (L.edgeEnd 2 0 (by decide)).1) (d : Line → ℚ) (x : ∀ τ, L.multiplicitySpace τ) :
    L.modifiedSixJ ℚ I₀ d x = d (L.edgeEnd 2 0 (by decide)).1 *
      ∏ v, Pointed.scalar (x (TetrahedralLabelling.frame v)) := by
  have hcap : ∀ e : Line × Bool, Pointed.scalar (PlanarPiece.value
      (toPlanarPiece (graphCoupons Line) (.inr (.inl (e.1, e.2, true))))) = 1 := fun e =>
    (scalar_cap oneChar (fun _ _ => (one_mul 1).symm) e).trans (by
      cases h : e.2 <;> simp [turnFactor, h])
  have hlow : Pointed.scalar ((denote (graphCoupons Line)).map (L.tetrahedralGraph x).lower) =
      Pointed.scalar (x (TetrahedralLabelling.frame 2)) *
        (Pointed.scalar (x (TetrahedralLabelling.frame 1)) *
          (Pointed.scalar (x (TetrahedralLabelling.frame 0)) *
            (1 * (1 * (Pointed.scalar (x (TetrahedralLabelling.frame 3)) * (1 * (1 * 1))))))) := by
    dsimp only [TetrahedralLabelling.tetrahedralGraph, TetrahedralLabelling.vertexAmong,
      TetrahedralLabelling.capAmong]
    refine scalar_layer_comp (graphCoupons Line) _ _ _ _ _ _ _ _ rfl ?_
    refine scalar_layer_comp (graphCoupons Line) _ _ _ _ _ _ _ _ rfl ?_
    refine scalar_layer_comp (graphCoupons Line) _ _ _ _ _ _ _ _ rfl ?_
    refine scalar_layer_comp (graphCoupons Line) _ _ _ _ _ _ _ _ (hcap _) ?_
    refine scalar_layer_comp (graphCoupons Line) _ _ _ _ _ _ _ _ (hcap _) ?_
    refine scalar_layer_comp (graphCoupons Line) _ _ _ _ _ _ _ _ rfl ?_
    refine scalar_layer_comp (graphCoupons Line) _ _ _ _ _ _ _ _ (hcap _) ?_
    refine scalar_layer_comp (graphCoupons Line) _ _ _ _ _ _ _ _ (hcap _) ?_
    exact (scalar_drawingLayer (graphCoupons Line) _ _ _ _ _ _ _).trans (hcap _)
  have hup :
      Pointed.scalar ((denote (graphCoupons Line)).map (L.tetrahedralGraph x).upper) = 1 := by
    dsimp only [TetrahedralLabelling.tetrahedralGraph, TetrahedralLabelling.capAmong]
    exact (scalar_drawingLayer (graphCoupons Line) _ _ _ _ _ _ _).trans (hcap _)
  rw [TetrahedralLabelling.modifiedSixJ_eq_cutValue L hI,
    cutValue_eq oneChar (fun _ _ => (one_mul 1).symm), hlow, hup, Fin.prod_univ_four]
  simp [TetrahedralLabelling.tetrahedralGraph]
  left
  ring

/-! ### States and faces -/

/-- The numberings: that of the second tetrahedron is mirrored. -/
abbrev numbering (t : Bool) : Equiv.Perm (Fin 4) := bif t then Equiv.swap 0 1 else 1

/-- A numbering is positive where it carries the orientation to each barycentre. -/
theorem isPositiveNumbering_of_pole (o : Manifold.Orientation (𝓡 3) Space)
    (π : Bool → Equiv.Perm (Fin 4)) (h : ∀ t, o.toFun (DoubleSphere.pole t) =
      (DoubleSphere.stdBasis.map (DoubleSphere.linearPart t (π t))).orientation) :
    tri.IsPositiveNumbering o π := fun t => by
  obtain ⟨⟨g, hg⟩, hloc⟩ := DoubleSphere.exists_localForm t (π t)
  obtain ⟨hc, hA⟩ := hloc g hg
  refine ⟨g, DoubleSphere.linearPart t (π t), hg, ?_, (hA _).2 rfl⟩
  change o.toFun (g DoubleSphere.centre) = _
  rw [hc]
  exact h t

/-- Example. The numberings are positive for the standard orientation of the sphere. -/
theorem numbering_isPositive :
    hTri.tri.IsPositiveNumbering (Manifold.sphereOrientation 3) numbering :=
  isPositiveNumbering_of_pole _ numbering DoubleSphere.sphereOrientation_pole

/-- The degrees that a function on the edges gives. -/
abbrev edgeDeg (c : tri.Edge → Line) (s : TetEdge) : ℤ × ZMod 2 := (c (edgePair.symm s)).deg

/-- The edge between two vertices does not depend on the tetrahedron. -/
theorem edgeBetween_eq (t : Bool) (a b : Fin 4) (h : a ≠ b) :
    hTri.edgeBetween t a b h = edgePair.symm ⟨{a, b}, Finset.card_pair h⟩ :=
  edgePair.injective (edgePair.apply_symm_apply _).symm

/-- The sign with which an edge read from `a` to `b` counts in the edge `s`. -/
abbrev sgn (a b : Fin 4) (s : TetEdge) : ℤ :=
  if s.1 = {a, b} then (if a < b then 1 else -1) else 0

/-- The signs in which the edges of a face count, seen from a tetrahedron. -/
abbrev rowSgn (π : Equiv.Perm (Fin 4)) (τ : alternatingGroup (Fin 4)) (s : TetEdge) : ℤ :=
  sgn (π (oppositeEdge (τ.1 0) (τ.1 1)).1) (π (oppositeEdge (τ.1 0) (τ.1 1)).2) s +
    sgn (π (oppositeEdge (τ.1 0) (τ.1 3)).1) (π (oppositeEdge (τ.1 0) (τ.1 3)).2) s +
    sgn (π (oppositeEdge (τ.1 0) (τ.1 2)).1) (π (oppositeEdge (τ.1 0) (τ.1 2)).2) s

/-- The sum round a face. -/
abbrev flux (w : TetEdge → ℤ × ZMod 2) (f : Fin 4) : ℤ × ZMod 2 :=
  ∑ s, rowSgn 1 (TetrahedralLabelling.frame f) s • w s

/-- The labelled graph of a tetrahedron for a function on the edges. -/
abbrev graphOf (c : tri.Edge → Line) (t : Bool) : TetrahedralLabelling Line :=
  hTri.labelling c upward t (numbering t)

/-- The degree of an end of the graph of a tetrahedron. -/
theorem deg_signedEnd (c : tri.Edge → Line) (t : Bool) (a b : Fin 4) (h : a ≠ b) :
    (signedEnd id ((graphOf c t).edgeEnd a b h)).deg =
      ∑ s, sgn (numbering t (oppositeEdge a b).1) (numbering t (oppositeEdge a b).2) s •
        edgeDeg c s := by
  have hn : numbering t (oppositeEdge a b).1 ≠ numbering t (oppositeEdge a b).2 :=
    (numbering t).injective.ne (by revert a b; decide)
  change (signedEnd id (c (hTri.edgeBetween t _ _ hn), decide (_ < _))).deg = _
  rw [edgeBetween_eq]
  generalize numbering t (oppositeEdge a b).1 = x at hn ⊢
  generalize numbering t (oppositeEdge a b).2 = y at hn ⊢
  rw [Finset.sum_eq_single (⟨{x, y}, Finset.card_pair hn⟩ : TetEdge)]
  · by_cases hxy : x < y
    · simp [signedEnd, sgn, hxy]
    · simp [signedEnd, sgn, hxy]
  · intro s _ hs
    rw [sgn, if_neg fun e => hs (Subtype.ext e), zero_smul]
  · simp

/-- The ends at a face add up to the sum round it, with the opposite sign on the other side. -/
theorem deg_ends (c : tri.Edge → Line) (t : Bool) (τ : alternatingGroup (Fin 4)) :
    (rowObj (endRow id ((graphOf c t).ends τ))).deg =
      (bif t then -1 else 1 : ℤ) • flux (edgeDeg c) (numbering t (τ.1 0)) := by
  have hsgn : ∀ (t : Bool) (τ : alternatingGroup (Fin 4)) (s : TetEdge), rowSgn (numbering t) τ s =
      (bif t then -1 else 1) * rowSgn 1 (TetrahedralLabelling.frame (numbering t (τ.1 0))) s := by
    decide +kernel
  simp only [TetrahedralLabelling.ends, endRow, List.map, rowObj, Pointed.deg_tensorObj]
  rw [deg_signedEnd, deg_signedEnd, deg_signedEnd, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← add_smul, ← add_smul, smul_smul, ← hsgn, ← add_assoc]

/-- The first edge used at a face on the side `s`. -/
abbrev baseFrame (f : Fin 4) (s : Bool) : alternatingGroup (Fin 4) :=
  TetrahedralLabelling.frame ((numbering s).symm f)

theorem side_baseFrame (f : Fin 4) (s : Bool) :
    hTri.tri.side (f, s) = (s, numbering s ((baseFrame f s).1 0)) := by
  have hv : ∀ v : Fin 4, (TetrahedralLabelling.frame v).1 0 = v := by decide
  change (s, f) = _
  rw [hv, Equiv.apply_symm_apply]

/-- The scalar of a symmetrised family is that at the first edge used. -/
theorem scalar_symmetrized {c : tri.Edge → Line} {f : Fin 4} {s : Bool}
    (x : hTri.SideVectors c upward numbering f s)
    (hx : hTri.IsSymmetrizedSide c upward numbering x) (t : Bool)
    (τ : alternatingGroup (Fin 4)) (h : hTri.tri.side (f, s) = (t, numbering t (τ.1 0))) :
    Pointed.scalar (x t τ h) = Pointed.scalar (x s (baseFrame f s) (side_baseFrame f s)) := by
  obtain ⟨rfl, hf⟩ : s = t ∧ f = numbering t (τ.1 0) := Prod.ext_iff.1 h
  have hcase : ∀ (s : Bool) (τ : alternatingGroup (Fin 4)),
      τ = baseFrame (numbering s (τ.1 0)) s ∨
      τ = baseFrame (numbering s (τ.1 0)) s * TetrahedralLabelling.turn ∨
      τ = baseFrame (numbering s (τ.1 0)) s * TetrahedralLabelling.turn *
        TetrahedralLabelling.turn := by
    decide +kernel
  have hcongr : ∀ (σ σ' : alternatingGroup (Fin 4)) (_ : σ = σ')
      (hσ : hTri.tri.side (f, s) = (s, numbering s (σ.1 0)))
      (hσ' : hTri.tri.side (f, s) = (s, numbering s (σ'.1 0))),
      Pointed.scalar (x s σ hσ) = Pointed.scalar (x s σ' hσ') := fun σ σ' e _ _ => by
    subst e
    rfl
  have hfix : ∀ σ : alternatingGroup (Fin 4), (σ * TetrahedralLabelling.turn).1 0 = σ.1 0 := by
    decide +kernel
  have hturn : ∀ (σ : alternatingGroup (Fin 4))
      (hσ : hTri.tri.side (f, s) = (s, numbering s (σ.1 0)))
      (hσ' : hTri.tri.side (f, s) =
        (s, numbering s ((σ * TetrahedralLabelling.turn).1 0))),
      Pointed.scalar (x s (σ * TetrahedralLabelling.turn) hσ') = Pointed.scalar (x s σ hσ) :=
    fun σ hσ _ => (congrArg Pointed.scalar (hx s σ hσ)).trans (scalar_cyclicMap _ _ _)
  have h0 := side_baseFrame f s
  have h1 : hTri.tri.side (f, s) =
      (s, numbering s ((baseFrame f s * TetrahedralLabelling.turn).1 0)) := by
    rw [hfix]
    exact h0
  have h2 : hTri.tri.side (f, s) = (s, numbering s ((baseFrame f s * TetrahedralLabelling.turn *
      TetrahedralLabelling.turn).1 0)) := by
    rw [hfix]
    exact h1
  have hτ := hcase s τ
  rw [← hf] at hτ
  rcases hτ with e | e | e
  · exact hcongr _ _ e h h0
  · exact (hcongr _ _ e h h1).trans (hturn _ h0 h1)
  · exact (hcongr _ _ e h h2).trans ((hturn _ h1 h2).trans (hturn _ h0 h1))

/-- The difference of the potential along an edge, to the larger vertex. -/
abbrev baseDeg (s : TetEdge) : ℤ :=
  ∑ a ∈ s.1, ∑ b ∈ s.1, if a < b then potential b - potential a else 0

theorem baseDeg_pair {a b : Fin 4} (hab : a < b) :
    baseDeg ⟨{a, b}, Finset.card_pair hab.ne⟩ = potential b - potential a ∧
      potential b - potential a ≠ 0 := by
  revert a b
  decide

/-- The function on the edges with second coordinates `g`. -/
def stateOf (g : TetEdge → ZMod 2) (e : tri.Edge) : Line :=
  ⟨(baseDeg (edgePair e), g (edgePair e))⟩

theorem edgeDeg_stateOf (g : TetEdge → ZMod 2) (s : TetEdge) :
    edgeDeg (stateOf g) s = (baseDeg s, g s) := by
  simp only [edgeDeg, stateOf, Equiv.apply_symm_apply]

/-- Value. A state gives to every edge, for every system of representatives, one of the two lines
of the degree of the colouring in the direction of the edge. -/
theorem states_eq (A : RepresentativeSystem ℚ degree {0}) :
    hTri.states colouring upward A = Set.range stateOf := by
  have hval : ∀ a b : Fin 4, a < b → colouring.value false a b = potential b - potential a :=
    fun _ _ _ => rfl
  ext c
  constructor
  · intro hc
    refine ⟨fun s => (edgeDeg c s).2, funext fun e => ?_⟩
    obtain ⟨s, rfl⟩ := edgePair.symm.surjective e
    obtain ⟨a, b, hab, hs⟩ : ∃ a b : Fin 4, a < b ∧ s.1 = {a, b} := by revert s; decide
    obtain rfl : s = ⟨{a, b}, Finset.card_pair hab.ne⟩ := Subtype.ext hs
    have hm := hc false a b hab.ne (decide_eq_true hab)
    rw [edgeBetween_eq, reps_eq A (by simpa using (baseDeg_pair hab).2)] at hm
    obtain ⟨z, hz⟩ := hm
    simp only [stateOf, edgeDeg, Equiv.apply_symm_apply, (baseDeg_pair hab).1, ← hz]
    rfl
  · rintro ⟨g, rfl⟩ t a b h hab
    have hab' : a < b := of_decide_eq_true hab
    rw [show hTri.edgeBetween t a b h = _ from edgeBetween_eq t a b h,
      reps_eq A (by simpa [colouring] using (baseDeg_pair hab').2)]
    refine ⟨g ⟨{a, b}, Finset.card_pair h⟩, ?_⟩
    simp only [stateOf, Equiv.apply_symm_apply, (baseDeg_pair hab').1]
    rfl

/-- A state is determined by the second coordinates of its colours. -/
theorem stateOf_injective : Function.Injective stateOf := fun g g' h => funext fun s => by
  simpa [stateOf] using congrArg (fun c => (c (edgePair.symm s)).deg.2) h

/-- Value. There are `2 ^ 6` states, and so not only one. -/
theorem ncard_states (A : RepresentativeSystem ℚ degree {0}) :
    (hTri.states colouring upward A).ncard = 64 := by
  rw [states_eq A, Set.ncard_range_of_injective stateOf_injective, Nat.card_eq_fintype_card]
  decide

/-- The scalar of the basis vectors at the first edge used. -/
abbrev baseScalar {c : tri.Edge → Line} {δ : ℚ}
    (B : hTri.FaceBases ℚ degree {0} (fun _ => δ) c upward numbering) (f : Fin 4) (s : Bool)
    (i : Fin (B.dim f)) : ℚ :=
  Pointed.scalar (B.vec f s i s (baseFrame f s) (side_baseFrame f s))

/-- The scalar of a basis vector is the same at every first edge. -/
theorem scalar_vec {c : tri.Edge → Line} {δ : ℚ}
    (B : hTri.FaceBases ℚ degree {0} (fun _ => δ) c upward numbering) (f : Fin 4) (s : Bool)
    (i : Fin (B.dim f)) (t : Bool) (τ : alternatingGroup (Fin 4))
    (h : hTri.tri.side (f, s) = (t, numbering t (τ.1 0))) :
    Pointed.scalar (B.vec f s i t τ h) = baseScalar B f s i :=
  scalar_symmetrized _ (B.symmetrized f s i) t τ h

/-- Lines of non-zero degree are generic simple objects. -/
theorem isGenericSimple_line {x : Line} (h : x.deg.1 ≠ 0) :
    IsGenericSimple ℚ degree {0} x :=
  ⟨Pointed.isSimple x, x.deg.1, by simpa using h, rfl⟩

/-- The colours of a state avoid the degree zero. -/
theorem deg_stateOf_ne_zero (g : TetEdge → ZMod 2) (e : tri.Edge) : (stateOf g e).deg.1 ≠ 0 := by
  have key : ∀ s : TetEdge, baseDeg s ≠ 0 := by decide
  exact key _

/-- At a face the bases on the two sides are dual for `δ` times the product of the scalars. -/
theorem baseScalar_dual {c : tri.Edge → Line} {δ : ℚ}
    (hgen : ∀ e, (c e).deg.1 ≠ 0)
    (B : hTri.FaceBases ℚ degree {0} (fun _ => δ) c upward numbering) (f : Fin 4)
    (i j : Fin (B.dim f)) :
    δ * (baseScalar B f false i * baseScalar B f true j) = if i = j then 1 else 0 := by
  obtain ⟨t', τ', h', -, -, he, hval⟩ := B.dual f i j false _ (side_baseFrame f false)
  replace hval := (thetaPairing_lines oneChar (fun _ _ => (one_mul 1).symm) _ _ _ _ _ _ _
    (isGenericSimple_line (hgen _))).symm.trans hval
  have hscalar : ∀ {X Y Z : Line} (φ : X ⟶ Y) (e : Y = Z),
      Pointed.scalar (φ ≫ eqToHom e) = Pointed.scalar φ := fun φ e => by
    subst e
    simp
  rw [hscalar] at hval
  erw [scalar_vec B f false i _ _ (side_baseFrame f false), scalar_vec B f true j t' τ' h'] at hval
  rw [← hval]
  simp [turnFactor]

/-- Value. A face has one pair of dual vectors where the sum round it is zero and none
elsewhere, whatever the bases. -/
theorem dim_eq {c : tri.Edge → Line} {δ : ℚ} (hgen : ∀ e, (c e).deg.1 ≠ 0)
    (B : hTri.FaceBases ℚ degree {0} (fun _ => δ) c upward numbering) (f : Fin 4) :
    B.dim f = if flux (edgeDeg c) f = 0 then 1 else 0 := by
  have hone : ∀ i : Fin (B.dim f), δ * (baseScalar B f false i * baseScalar B f true i) = 1 :=
    fun i => by simpa using baseScalar_dual hgen B f i i
  split
  · rename_i h0
    have hdeg : ∀ (τ : alternatingGroup (Fin 4))
        (_ : hTri.tri.side (f, false) = (false, numbering false (τ.1 0))),
        (𝟙_ Line).deg = (rowObj (endRow id ((graphOf c false).ends τ))).deg := fun τ h => by
      obtain rfl : f = numbering false (τ.1 0) := congrArg _root_.Prod.snd h
      rw [deg_ends, h0, smul_zero]
      rfl
    let u : hTri.SideVectors c upward numbering f false := fun t τ h =>
      Pointed.ofScalar 1 (by
        obtain rfl : t = false := (congrArg _root_.Prod.fst h).symm
        exact hdeg τ h)
    have hu : hTri.IsSymmetrizedSide c upward numbering u := fun t τ h =>
      Pointed.hom_ext (by rw [scalar_cyclicMap]; simp [u])
    obtain ⟨a, ha⟩ := B.span f false u hu
    have hne : B.dim f ≠ 0 := fun h => by
      have := congrArg Pointed.scalar (ha false (baseFrame f false) (side_baseFrame f false))
      have : IsEmpty (Fin (B.dim f)) := by rw [h]; infer_instance
      simp [u] at *
    have hle : B.dim f ≤ 1 := by
      by_contra hlt
      let i : Fin (B.dim f) := ⟨0, by omega⟩
      let j : Fin (B.dim f) := ⟨1, by omega⟩
      have hij := baseScalar_dual hgen B f i j
      rw [if_neg (by simp [i, j, Fin.ext_iff])] at hij
      refine one_ne_zero (α := ℚ) ?_
      calc (1 : ℚ) = δ * (baseScalar B f false i * baseScalar B f true i) *
            (δ * (baseScalar B f false j * baseScalar B f true j)) := by
              rw [hone i, hone j, mul_one]
        _ = δ * (baseScalar B f false i * baseScalar B f true j) *
            (δ * (baseScalar B f false j * baseScalar B f true i)) := by ring
        _ = 0 := by rw [hij, zero_mul]
    omega
  · rename_i h0
    refine Nat.eq_zero_of_not_pos fun hpos => ?_
    have := hone ⟨0, hpos⟩
    rw [baseScalar, Pointed.scalar_eq_zero] at this
    · simp at this
    · intro he
      refine h0 ?_
      have hf : f = numbering false ((baseFrame f false).1 0) :=
        congrArg _root_.Prod.snd (side_baseFrame f false)
      rw [deg_ends, ← hf] at he
      simpa using he.symm

/-- Example. Dual bases for constant `δ`: one on one side, its inverse on the other. -/
def faceBases (c : tri.Edge → Line) (hgen : ∀ e, (c e).deg.1 ≠ 0) (δ : ℚ) (hδ : δ ≠ 0) :
    hTri.FaceBases ℚ degree {0} (fun _ => δ) c upward numbering where
  dim f := if flux (edgeDeg c) f = 0 then 1 else 0
  vec f s i t τ h := Pointed.ofScalar (bif s then δ⁻¹ else 1) (by
    obtain ⟨rfl, rfl⟩ : s = t ∧ f = numbering t (τ.1 0) := Prod.ext_iff.1 h
    have h0 : flux (edgeDeg c) (numbering s (τ.1 0)) = 0 := by
      by_contra h0
      simp only [if_neg h0] at i
      exact i.elim0
    rw [deg_ends, h0, smul_zero]
    rfl)
  symmetrized f s i t τ h := Pointed.hom_ext (by rw [scalar_cyclicMap]; simp)
  span f s x hx := by
    refine ⟨fun _ => Pointed.scalar (x s (baseFrame f s) (side_baseFrame f s)) *
      (bif s then δ else 1), fun t τ h => Pointed.hom_ext ?_⟩
    rw [Pointed.scalar_sum, scalar_symmetrized x hx t τ h]
    by_cases h0 : flux (edgeDeg c) f = 0
    · simp [if_pos h0]
      cases s <;> simp [hδ]
    · rw [Pointed.scalar_eq_zero (x s (baseFrame f s) (side_baseFrame f s))]
      · simp
      · intro he
        refine h0 ?_
        have hf : f = numbering s ((baseFrame f s).1 0) :=
          congrArg _root_.Prod.snd (side_baseFrame f s)
        rw [deg_ends, ← hf] at he
        cases s <;> simpa using he.symm
  dual f i j t τ h := by
    obtain ⟨rfl, rfl⟩ : false = t ∧ f = numbering t (τ.1 0) := Prod.ext_iff.1 h
    have hτ : ∀ τ : alternatingGroup (Fin 4),
        Equiv.swap 0 1 * τ.1 * Equiv.swap 1 2 ∈ alternatingGroup (Fin 4) := fun τ => by
      rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_mul,
        Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide),
        Equiv.Perm.mem_alternatingGroup.1 τ.2]
      rfl
    have hact : ∀ k, numbering true ((Equiv.swap 0 1 * τ.1 * Equiv.swap 1 2 : Equiv.Perm (Fin 4)) k)
        = τ.1 (Equiv.swap 1 2 k) := fun k => Equiv.swap_apply_self _ _ _
    refine ⟨true, ⟨_, hτ τ⟩, Prod.ext rfl (hact 0).symm, hact 1, hact 2, ?_, ?_⟩
    · have hends : ∀ τ : alternatingGroup (Fin 4),
          let τ' : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * τ.1 * Equiv.swap 1 2
          ∀ k : Fin 3, ∀ a b : Fin 4,
            (a, b) = oppositeEdge (τ' 0) (τ' (![1, 3, 2] k)) →
            ({numbering true a, numbering true b} : Finset (Fin 4)) =
                {(oppositeEdge (τ.1 0) (τ.1 (![2, 3, 1] k))).1,
                  (oppositeEdge (τ.1 0) (τ.1 (![2, 3, 1] k))).2} ∧
              decide (numbering true a < numbering true b) =
                !decide ((oppositeEdge (τ.1 0) (τ.1 (![2, 3, 1] k))).1 <
                  (oppositeEdge (τ.1 0) (τ.1 (![2, 3, 1] k))).2) := by
        decide +kernel
      have he : ∀ (k : Fin 3)
          (hx : ((Equiv.swap 0 1 * τ.1 * Equiv.swap 1 2 : Equiv.Perm (Fin 4)) 0) ≠
          (Equiv.swap 0 1 * τ.1 * Equiv.swap 1 2 : Equiv.Perm (Fin 4)) (![1, 3, 2] k))
          (hy : τ.1 0 ≠ τ.1 (![2, 3, 1] k)),
          (graphOf c true).edgeEnd ((Equiv.swap 0 1 * τ.1 * Equiv.swap 1 2 : Equiv.Perm (Fin 4)) 0)
              ((Equiv.swap 0 1 * τ.1 * Equiv.swap 1 2 : Equiv.Perm (Fin 4)) (![1, 3, 2] k)) hx =
            flipEnd ((graphOf c false).edgeEnd (τ.1 0) (τ.1 (![2, 3, 1] k)) hy) := fun k hx hy => by
        obtain ⟨h1, h2⟩ := hends τ k _ _ rfl
        refine Prod.ext ?_ h2
        change c (hTri.edgeBetween true _ _ _) = c (hTri.edgeBetween false _ _ _)
        rw [edgeBetween_eq, edgeBetween_eq]
        exact congrArg (fun s => c (edgePair.symm s)) (Subtype.ext h1)
      refine List.cons_eq_cons.2 ⟨he 0 _ _, List.cons_eq_cons.2 ⟨he 1 _ _, ?_⟩⟩
      exact congrArg (fun e => [e]) (he 2 _ _)
    · refine (thetaPairing_lines oneChar (fun _ _ => (one_mul 1).symm) _ _ _ _ _ _ _
        (isGenericSimple_line (hgen _))).trans ?_
      have hscalar : ∀ {X Y Z : Line} (φ : X ⟶ Y) (e : Y = Z),
          Pointed.scalar (φ ≫ eqToHom e) = Pointed.scalar φ := fun φ e => by
        subst e
        simp
      rw [hscalar]
      erw [Pointed.scalar_ofScalar, Pointed.scalar_ofScalar]
      have hsub : i = j := by
        have hi := i.2
        have hj := j.2
        refine Fin.ext ?_
        split at hi <;> split at hj <;> omega
      simp [turnFactor, hδ]
      exact (if_pos hsub).symm

/-- Value. At the vertex of the graph for the face opposite to `v₄` the edges run, in the cyclic
order, `v₂ v₁`, `v₃ v₂`, `v₁ v₃`; an edge from a larger to a smaller vertex runs into the face. -/
theorem labelling_values (g : TetEdge → ZMod 2) :
    (hTri.labelling (stateOf g) upward false 1).ends (TetrahedralLabelling.frame 3) =
      [(stateOf g (edgePair.symm ⟨{2, 1}, rfl⟩), false),
        (stateOf g (edgePair.symm ⟨{0, 2}, rfl⟩), true),
        (stateOf g (edgePair.symm ⟨{1, 0}, rfl⟩), false)] :=
  rfl

/-- The parity round a face. -/
abbrev parity (g : TetEdge → ZMod 2) (f : Fin 4) : ZMod 2 :=
  ∑ s, if s.1 ⊆ Finset.univ.erase f then g s else 0

/-- In a state the sum round a face is zero when its parity is. -/
theorem flux_stateOf (g : TetEdge → ZMod 2) (f : Fin 4) :
    flux (edgeDeg (stateOf g)) f = (0, parity g f) := by
  have h1 : ∀ f : Fin 4,
      ∑ s, rowSgn 1 (TetrahedralLabelling.frame f) s * baseDeg s = 0 := by decide +kernel
  have h2 : ∀ (f : Fin 4) (s : TetEdge) (z : ZMod 2),
      rowSgn 1 (TetrahedralLabelling.frame f) s • z =
        if s.1 ⊆ Finset.univ.erase f then z else 0 := by
    decide +kernel
  simp only [flux, edgeDeg_stateOf]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_sum, Prod.smul_fst, smul_eq_mul]
    exact h1 f
  · simp only [Prod.snd_sum, Prod.smul_snd, h2]

/-- The weights of the edges of a state: `β` on four edges and `δ` on two. -/
theorem prod_weights (c : hTri.tri.Edge → Line) (β δ : ℚ)
    [∀ e, Decidable (e ∈ hTri.linkEdges)] :
    (∏ e, if e ∈ hTri.linkEdges then (fun _ : Line => β) (c e) else (fun _ : Line => δ) (c e)) =
      β ^ 4 * δ ^ 2 := by
  rw [← Equiv.prod_comp edgePair.symm]
  have h : ∀ s : TetEdge, edgePair.symm s ∈ hTri.linkEdges ↔ InCycle s := fun s => by
    simp [Equiv.apply_symm_apply]
  simp only [h]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have h4 : (Finset.univ.filter InCycle).card = 4 := by decide
  have h2 : (Finset.univ.filter fun s => ¬InCycle s).card = 2 := by decide
  rw [h4, h2]

set_option maxHeartbeats 2000000 in
open Classical in
/-- Value. For a constant weight `β` and the modified dimension `δ` the state sum of the double is
`8 β⁴`, for every system of representatives and all dual bases: eight of the `64` states have
vectors at every face, and for each the contraction is `δ⁻²`. -/
theorem stateSum_double {β δ : ℚ} (hC : IsRelativeSpherical ℚ degree {0} fun _ : Line => δ)
    (hβ : IsStateSumWeight ℚ degree {0} fun _ : Line => β) (A : RepresentativeSystem ℚ degree {0})
    (B : ∀ c ∈ hTri.states colouring upward A,
      hTri.FaceBases ℚ degree {0} (fun _ => δ) c upward numbering) :
    hTri.stateSum (Manifold.sphereOrientation 3) (fun _ => δ) (fun _ => β) colouring
      colouring_isAdmissible upward numbering numbering_isPositive A B = 8 * β ^ 4 := by
  have hδ : δ ≠ 0 := hC.dim_ne_zero (lineOf 1 0) ⟨Pointed.isSimple _, 1, by simp, rfl⟩
  have hmem : ∀ g, stateOf g ∈ hTri.states colouring upward A := fun g => by
    rw [states_eq A]
    exact ⟨g, rfl⟩
  let e : (TetEdge → ZMod 2) ≃ hTri.states colouring upward A :=
    Equiv.ofBijective (fun g => ⟨stateOf g, hmem g⟩)
      ⟨fun g g' h => stateOf_injective (congrArg Subtype.val h), fun c => by
        obtain ⟨c, hc⟩ := c
        rw [states_eq A] at hc
        obtain ⟨g, rfl⟩ := hc
        exact ⟨g, rfl⟩⟩
  have hterm : ∀ g : TetEdge → ZMod 2,
      ∀ B : hTri.FaceBases ℚ degree {0} (fun _ => δ) (stateOf g) upward numbering,
      β ^ 4 * δ ^ 2 * (∑ r : ∀ f, Fin (B.dim f), ∏ t,
        (graphOf (stateOf g) t).modifiedSixJ ℚ (IsGenericSimple ℚ degree {0})
          (fun _ => δ) fun τ =>
          B.vec (numbering t (τ.1 0)) t (r _) t τ rfl) =
        if ∀ f, parity g f = 0 then β ^ 4 else 0 := fun g B => by
    have hdim : ∀ f, B.dim f = if parity g f = 0 then 1 else 0 := fun f => by
      rw [dim_eq (deg_stateOf_ne_zero g) B f]
      erw [flux_stateOf]
      simp
    split
    · rename_i hg
      have hd : ∀ f, B.dim f = 1 := fun f => by rw [hdim, if_pos (hg f)]
      have : ∀ f, Unique (Fin (B.dim f)) := fun f =>
        { default := ⟨0, by rw [hd]; omega⟩, uniq := fun a => Fin.ext (show a.1 = 0 by
            have := a.2
            have := hd f
            omega) }
      rw [Fintype.sum_unique]
      have hI : ∀ t, IsGenericSimple ℚ degree {0}
          ((graphOf (stateOf g) t).edgeEnd 2 0 (by decide)).1 := fun t =>
        isGenericSimple_line (deg_stateOf_ne_zero g _)
      simp only [modifiedSixJ_lines _ (hI _), Fintype.prod_bool]
      have hperm : ∀ (t : Bool) (F : Fin 4 → ℚ),
          ∏ v, F (numbering t ((TetrahedralLabelling.frame v).1 0)) = ∏ f, F f := fun t F => by
        have hv : ∀ v : Fin 4, (TetrahedralLabelling.frame v).1 0 = v := by decide
        simp only [hv]
        exact Equiv.prod_comp (numbering t) F
      have hp : ∀ t : Bool, ∏ v, Pointed.scalar (B.vec (numbering t
          ((TetrahedralLabelling.frame v).1 0)) t ((default : ∀ f, Fin (B.dim f)) _) t
            (TetrahedralLabelling.frame v) rfl) =
          ∏ f, baseScalar B f t ((default : ∀ f, Fin (B.dim f)) f) := fun t =>
        (Finset.prod_congr rfl fun v _ => scalar_vec B _ _ _ _ _ rfl).trans
          (hperm t fun f => baseScalar B f t ((default : ∀ f, Fin (B.dim f)) f))
      erw [hp true, hp false]
      have hprod : ∀ f, baseScalar B f false ((default : ∀ f, Fin (B.dim f)) f) *
          baseScalar B f true ((default : ∀ f, Fin (B.dim f)) f) = δ⁻¹ := fun f => by
        refine eq_inv_of_mul_eq_one_right ?_
        exact (baseScalar_dual (deg_stateOf_ne_zero g) B f _ _).trans (if_pos rfl)
      have hall := Finset.prod_congr (rfl : Finset.univ = (Finset.univ : Finset (Fin 4)))
        fun f _ => hprod f
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hall
      field_simp at hall ⊢
      linear_combination β ^ 4 * hall
    · rename_i hg
      obtain ⟨f, hf⟩ := not_forall.1 hg
      have : IsEmpty (∀ f, Fin (B.dim f)) := ⟨fun r => by
        have := (r f).2
        have h0 : B.dim f = 0 := (hdim f).trans (if_neg hf)
        omega⟩
      simp
  unfold HTriangulation.stateSum
  rw [← finsum_comp_equiv e, finsum_eq_sum_of_fintype]
  refine (Finset.sum_congr rfl fun g _ => ?_).trans
    (b := ∑ g : TetEdge → ZMod 2, if ∀ f, parity g f = 0 then β ^ 4 else 0) ?_
  · refine Eq.trans ?_ (hterm g (B (stateOf g) (hmem g)))
    have he : e g = ⟨stateOf g, hmem g⟩ := rfl
    rw [he]
    refine congrArg₂ (· * ·) ?_ ?_
    · convert prod_weights (stateOf g) β δ using 4
    · refine Finset.sum_congr ?_ fun r _ => Finset.prod_congr ?_ fun t _ => rfl <;>
      · ext
        simp
  · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have h8 : (Finset.univ.filter fun g : TetEdge → ZMod 2 => ∀ f, parity g f = 0).card = 8 := by
      decide +kernel
    exact congrArg (fun n : ℕ => (n : ℚ) * β ^ 4) h8

/-- Value. With the weight one half the state sum of the double is one half. -/
theorem stateSum_double_half (δ : ℚ) (hδ : δ ≠ 0) :
    hTri.stateSum (Manifold.sphereOrientation 3) (fun _ => δ) (fun _ => (1 : ℚ) / 2) colouring
      colouring_isAdmissible upward numbering numbering_isPositive
      (lineReps isSmallSymmetric_zero) (fun c hc => faceBases c (by
        obtain ⟨g, rfl⟩ := (states_eq _).le hc
        exact deg_stateOf_ne_zero g) δ hδ)
      (isRelativeSpherical_line isSmallSymmetric_zero hδ) isStateSumWeight_half = 1 / 2 := by
  rw [stateSum_double _ isStateSumWeight_half]
  norm_num

/-- Example. For a state of the double there are dual bases, with one vector on each side of the
first face: the first edge on one side is matched with the last on the other. -/
theorem exists_faceBases_dim_one :
    ∃ B : hTri.FaceBases ℚ degree {0} (fun _ => (1 : ℚ)) (stateOf fun _ => 0) upward numbering,
      B.dim (0 : Fin 4) = 1 :=
  ⟨faceBases (stateOf fun _ => 0) (deg_stateOf_ne_zero _) 1 one_ne_zero, by
    show (if flux (edgeDeg (stateOf fun _ => 0)) 0 = 0 then 1 else 0) = 1
    rw [flux_stateOf]
    simp [parity]⟩

/-! ### The auxiliary choices -/

section Choices

universe w₁ w v u

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {L : Set M} {H : HTriangulation M L} {o : Manifold.Orientation (𝓡 3) M}
  {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {G : Type w₁} [AddCommGroup G] {𝒞 : G → ObjectProperty C} {X : Set G}
  {d : C → k} {Φ : H.Colouring G}

/-- The auxiliary choices of the state sum of a colouring. -/
structure Choices (o : Manifold.Orientation (𝓡 3) M) (𝒞 : G → ObjectProperty C) (X : Set G)
    (d : C → k) (Φ : H.Colouring G) where
  /-- The directions of the edges. -/
  dir : H.EdgeDirection
  /-- The numberings of the vertices of the tetrahedra. -/
  num : H.tri.Tet → Equiv.Perm (Fin 4)
  /-- The numberings are positive. -/
  positive : H.tri.IsPositiveNumbering o num
  /-- The representatives. -/
  system : RepresentativeSystem k 𝒞 X
  /-- Dual bases at the faces for every state. -/
  bases : ∀ c ∈ H.states Φ dir system, H.FaceBases k 𝒞 X d c dir num

/-- The state sum of an admissible colouring for given choices, the modified dimension `d` and the
weight `b`. -/
def Choices.stateSum (s : Choices o 𝒞 X d Φ) (hC : IsRelativeSpherical k 𝒞 X d) {b : C → k}
    (hb : IsStateSumWeight k 𝒞 X b) (hΦ : Φ.IsAdmissible X) : k :=
  H.stateSum o d b Φ hΦ s.dir s.num s.positive s.system s.bases

end Choices

/-! ### Vectors of morphisms -/

section Vectors

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C] {U V W : C}

/-- The vector of a morphism `U ⟶ V ⊗ W` at a vertex. -/
def splitVector (i : U ⟶ V ⊗ W) :
    𝟙_ C ⟶ rowObj (endRow id [(V, true), (W, true), (U, false)]) :=
  η_ U (Uᘁ : C) ≫ (i ▷ (Uᘁ : C)) ≫ (α_ V W (Uᘁ : C)).hom

/-- The vector of a morphism `V ⊗ W ⟶ U` at a vertex. -/
def mergeVector (p : V ⊗ W ⟶ U) :
    𝟙_ C ⟶ rowObj (endRow id [(U, true), (W, false), (V, false)]) :=
  η_ V (Vᘁ : C) ≫ (tensorRightHomEquiv V W (Wᘁ : C) U p ▷ (Vᘁ : C)) ≫
    (α_ U (Wᘁ : C) (Vᘁ : C)).hom

end Vectors

/-! ### Properties in a relative spherical category -/

section Properties

open Limits FurtherTheory FrobeniusSchur

universe w₁ w v u

variable {M : Type*} [TopologicalSpace M] {L : Set M} (H : HTriangulation M L)

/-- Property. Every H-triangulation has edge directions, and they are in bijection with the
choices of one of the two directions on every edge of the triangulation. -/
theorem edgeDirection_equiv :
    Nonempty H.EdgeDirection ∧ Nonempty (H.EdgeDirection ≃ (H.tri.Edge → Bool)) := by
  obtain ⟨ε₀⟩ := H.nonempty_edgeDirection
  have hperm : ∀ f a b (ha : a ≠ (H.tri.side (f, false)).2) (hb : b ≠ (H.tri.side (f, false)).2)
      (h : a ≠ b), H.edgeBetween (H.tri.side (f, true)).1 (H.tri.perm f a) (H.tri.perm f b)
        ((H.tri.perm f).injective.ne h) = H.edgeBetween (H.tri.side (f, false)).1 a b h :=
    fun f a b ha hb h => congrArg Prod.fst
      (HTriangulation.endBetween_perm (fun e => e) ε₀ f ha hb h)
  let dir : (H.tri.Edge → Bool) → H.EdgeDirection := fun r =>
    { forward := fun t a b =>
        if h : a = b then false else xor (ε₀.forward t a b) (r (H.edgeBetween t a b h))
      forward_self := fun t a => dif_pos rfl
      forward_swap := fun t a b h => by
        rw [dif_neg h, dif_neg (Ne.symm h), HTriangulation.edgeBetween_comm t h,
          ε₀.forward_swap t a b h]
        simp
      forward_perm := fun f a b ha hb => by
        by_cases h : a = b
        · subst h
          simp
        · rw [dif_neg h, dif_neg ((H.tri.perm f).injective.ne h),
            ε₀.forward_perm f a b ha hb, hperm f a b ha hb h] }
  refine ⟨⟨ε₀⟩, ⟨⟨fun ε => HTriangulation.edgeReversed ε₀ ε, dir, fun ε => ?_, fun r => ?_⟩⟩⟩
  · obtain ⟨fw, h₀, h₁, h₂⟩ := ε
    simp only [dir, HTriangulation.EdgeDirection.mk.injEq]
    funext t a b
    split_ifs with h
    · subst h
      exact (h₀ t a).symm
    · exact (HTriangulation.forward_eq_xor_edgeReversed ε₀ ⟨fw, h₀, h₁, h₂⟩ t a b h).symm
  · funext e
    obtain ⟨t, a, b, h, -, rfl⟩ := H.exists_forward ε₀ e
    have := HTriangulation.forward_eq_xor_edgeReversed ε₀ (dir r) t a b h
    simp only [dir, dif_neg h] at this
    exact (Bool.xor_right_inj.1 this).symm

/-- Value. The double has `2 ^ 6` directions of its edges. -/
theorem natCard_edgeDirection : Nat.card hTri.EdgeDirection = 64 := by
  obtain ⟨-, ⟨e⟩⟩ := edgeDirection_equiv hTri
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_bool,
    Nat.card_congr edgePair, Nat.card_eq_fintype_card]
  decide +kernel

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {G : Type w₁} [AddCommGroup G] {𝒞 : G → ObjectProperty C} {X : Set G}
  {d b : C → k}

/-- The objects of sets of objects sorted by degree. -/
abbrev memberOf (reps : G → Set C) (i : Σ g, reps g) : C := i.2

/-- Property. A category has a system of representatives exactly when it is relative spherical for
some modified dimension. -/
theorem nonempty_system_iff :
    Nonempty (RepresentativeSystem k 𝒞 X) ↔ ∃ d : C → k, IsRelativeSpherical k 𝒞 X d :=
  ⟨fun ⟨A⟩ => A.exists_isRelativeSpherical, fun ⟨_, hC⟩ => hC.nonempty_representativeSystem⟩

/-- Property. The members of the degrees in `X` may be left out of a system. -/
theorem exists_generic_system (A : RepresentativeSystem k 𝒞 X) :
    ∃ B : RepresentativeSystem k 𝒞 X, B.reps = fun g => {V | g ∉ X ∧ V ∈ A.reps g} :=
  let ⟨_, hC⟩ := A.exists_isRelativeSpherical
  ⟨{
    exists_isRelativeSpherical := ⟨_, hC⟩
    reps := fun g => {V | g ∉ X ∧ V ∈ A.reps g}
    mem_degree := fun g V hV => A.mem_degree g V hV.2
    isSimple := fun g V hV => A.isSimple g V hV.2
    hom_eq_zero := fun g V hV W hW => A.hom_eq_zero g V hV.2 W hW.2
    exists_dual := fun g V hV => (A.exists_dual g V hV.2).imp fun _ hW =>
      ⟨⟨hC.small.neg_notMem hV.1, hW.1⟩, hW.2⟩
    finite := fun g hg => (A.finite g hg).subset fun _ h => h.2
    exists_decomposition := fun g hg V hV => (A.exists_decomposition g hg V hV).imp fun _ h =>
      h.imp fun _ h => h.imp fun _ h => ⟨h.1, h.2.1, fun i => ⟨hg, h.2.2 i⟩⟩ }, rfl⟩

/-- Example. In a degree of `X` there may be no members: so for the lines, though they are
simple. -/
theorem exists_empty_reps : ∃ A : RepresentativeSystem ℚ degree {0}, A.reps 0 = ∅ := by
  obtain ⟨A, hA⟩ := exists_generic_system (lineReps isSmallSymmetric_zero)
  exact ⟨A, by simp [hA]⟩

/-- Property. Every simple object of a generic degree is isomorphic to exactly one representative,
and the duality of the representatives is a map. -/
theorem existsUnique_representative (A : RepresentativeSystem k 𝒞 X) :
    (∀ g, g ∉ X → ∀ V, 𝒞 g V → ModifiedTrace.IsSimple k V →
      ∃! W, W ∈ A.reps g ∧ Nonempty (V ≅ W)) ∧
    ∀ g, ∀ V ∈ A.reps g, ∃! W, W ∈ A.reps (-g) ∧ Nonempty ((Vᘁ : C) ≅ W) := by
  refine ⟨fun g hg V hV hs => ?_, fun g V hV => ?_⟩
  · obtain ⟨W, hW, ⟨e⟩⟩ := A.exists_iso g hg V hV hs
    exact ⟨W, ⟨hW, ⟨e⟩⟩, fun W' ⟨hW', ⟨e'⟩⟩ => A.eq_of_iso g _ hW' _ hW (e'.symm ≪≫ e)⟩
  · obtain ⟨W, hW, ⟨e⟩⟩ := A.exists_dual g V hV
    exact ⟨W, ⟨hW, ⟨e⟩⟩, fun W' ⟨hW', ⟨e'⟩⟩ => A.eq_of_iso _ _ hW' _ hW (e'.symm ≪≫ e)⟩

omit [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The degree of a simple object is unique. -/
theorem deg_unique (h𝒞 : IsGrading 𝒞) {V W : C} {g h : G} (hs : ModifiedTrace.IsSimple k V)
    (hV : 𝒞 g V) (hW : 𝒞 h W) (e : V ≅ W) : g = h :=
  by_contra fun hne => zero_ne_one (hs.1 (a₁ := (0 : k)) (a₂ := 1) (by
    simp only [zero_smul, one_smul]
    rw [← e.hom_inv_id, h𝒞.eq_zero_of_ne hV hW hne e.hom, zero_comp]))

/-- Property. In a generic degree the members lie in `I₀`, the generic simple objects, and every
modified dimension of the category is invertible on them. -/
theorem reps_subset_generic (hC : IsRelativeSpherical k 𝒞 X d) (A : RepresentativeSystem k 𝒞 X)
    {g : G} (hg : g ∉ X) {V : C} (hV : V ∈ A.reps g) :
    IsGenericSimple k 𝒞 X V ∧ IsUnit (d V) :=
  have h : IsGenericSimple k 𝒞 X V := ⟨(A.mem g V hV).2, g, hg, (A.mem g V hV).1⟩
  ⟨h, isUnit_iff_ne_zero.2 (hC.dim_ne_zero V h)⟩

/-- Property. The involution of the members: `i*` is the only member with a dual isomorphic to the
member `i`, and it has the opposite degree. -/
theorem star_eq_iff (A : RepresentativeSystem k 𝒞 X) (i j : Σ g, A.reps g) :
    (A.star i = j ↔ Nonempty (memberOf A.reps i ≅ ((memberOf A.reps j)ᘁ : C))) ∧
      (A.star i).1 = -i.1 := by
  obtain ⟨e⟩ := A.nonempty_star_iso i
  refine ⟨⟨?_, fun ⟨f⟩ => ?_⟩, rfl⟩
  · rintro rfl
    obtain ⟨w, -⟩ := FurtherTheory.existsUnique_familyIso e
    exact ⟨w⟩
  · obtain ⟨w, -⟩ := FurtherTheory.existsUnique_familyIso f
    exact A.index_eq_of_iso (e ≪≫ w.symm)

/-- Property. A member `i` with `i* = i` has the second Frobenius–Schur indicator `1` or `-1`. -/
theorem indicator_eq_one_or (A : RepresentativeSystem k 𝒞 X) {i : Σ g, A.reps g}
    (hi : A.star i = i) :
    indicator k 2 (memberOf A.reps i) = 1 ∨ indicator k 2 (memberOf A.reps i) = -1 :=
  mul_self_eq_one_iff.1 (FurtherTheorems.RelativeSpherical.indicator_two_mul_self
    (A.isSimple i.1 i.2 i.2.2) ((star_eq_iff A i i).1.1 hi).some)

/-- Property. Basic data on objects `V i` of degrees `deg i` give a system, when a degree outside
`X` has finitely many of them and its objects are sums of these. -/
theorem exists_system_of_basicData (hC : IsRelativeSpherical k 𝒞 X d) {I : Type*} {V : I → C}
    (D : BasicData k V) (deg : I → G) (hdeg : ∀ i, 𝒞 (deg i) (V i))
    (hfin : ∀ g, g ∉ X → {i | deg i = g}.Finite)
    (hsum : ∀ g, g ∉ X → ∀ W, 𝒞 g W → ∃ (n : ℕ) (s : Fin n → I) (c : Bicone fun q => V (s q)),
      c.pt = W ∧ Nonempty c.IsBilimit ∧ ∀ q, deg (s q) = g) :
    ∃ A : RepresentativeSystem k 𝒞 X, ∀ g, A.reps g = V '' {i | deg i = g} := by
  exact ⟨{
    exists_isRelativeSpherical := ⟨d, hC⟩
    reps := fun g => V '' {i | deg i = g}
    mem_degree := by
      rintro g _ ⟨i, rfl, rfl⟩
      exact hdeg i
    isSimple := by
      rintro g _ ⟨i, rfl, rfl⟩
      exact D.isSimple i
    hom_eq_zero := by
      rintro g _ ⟨i, -, rfl⟩ _ ⟨j, -, rfl⟩ hne f
      exact D.hom_eq_zero i j (fun h => hne (congrArg V h)) f
    exists_dual := by
      rintro g _ ⟨i, rfl, rfl⟩
      have e : V (D.star i) ≅ ((V i)ᘁ : C) := D.iso _ i (D.star_star i)
      exact ⟨_, ⟨D.star i, deg_unique hC.grading (D.isSimple _) (hdeg _)
        (hC.grading.rightDual_mem (hdeg i)) e, rfl⟩, ⟨e.symm⟩⟩
    finite := fun g hg => (hfin g hg).image V
    exists_decomposition := fun g hg W hW => by
      obtain ⟨n, s, b, hb, hl, hs⟩ := hsum g hg W hW
      exact ⟨n, _, b, hb, hl, fun q => ⟨s q, hs q, rfl⟩⟩ }, fun _ => rfl⟩

/-- Property. On the reversed edge a state gives the dual colour: it is isomorphic to the
representative of the degree of that direction. -/
theorem states_reversed {Φ : H.Colouring G} {ε : H.EdgeDirection}
    (A : RepresentativeSystem k 𝒞 X) {c : H.tri.Edge → C} (hc : c ∈ H.states Φ ε A)
    (t : H.tri.Tet) (a b : Fin 4) (h : a ≠ b) (hf : ε.forward t a b = false) :
    ∃ W ∈ A.reps (Φ.value t a b), Nonempty (((c (H.edgeBetween t a b h))ᘁ : C) ≅ W) := by
  have hf' : ε.forward t b a = true := by rw [ε.forward_swap t a b h, hf]; rfl
  have hm := A.exists_dual _ _ (hc t b a h.symm hf')
  rwa [HTriangulation.edgeBetween_comm t h, ← Φ.value_swap] at hm

/-- Property. The two functions of the state sum have the same value on a colour and on its dual,
so they do not depend on the direction of the edge. -/
theorem states_weights (hC : IsRelativeSpherical k 𝒞 X d) (hb : IsStateSumWeight k 𝒞 X b)
    {Φ : H.Colouring G} (hΦ : Φ.IsAdmissible X) {ε : H.EdgeDirection}
    {A : RepresentativeSystem k 𝒞 X} {c : H.tri.Edge → C} (hc : c ∈ H.states Φ ε A)
    (e : H.tri.Edge) : d ((c e)ᘁ : C) = d (c e) ∧ b ((c e)ᘁ : C) = b (c e) :=
  have h := HTriangulation.isGenericSimple_of_mem_states hΦ hc e
  ⟨hC.dim_rightDual _ h, hb.rightDual _ h⟩

omit [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C] [Category.{v} C] in
/-- Property. An even renumbering of the vertices of a tetrahedron turns its labelled graph by the
same permutation. -/
theorem labelling_renumber (c : H.tri.Edge → C) (ε : H.EdgeDirection) (t : H.tri.Tet)
    (π : Equiv.Perm (Fin 4)) (σ : alternatingGroup (Fin 4)) :
    H.labelling c ε t (π * σ.1) = (H.labelling c ε t π).relabel σ :=
  HTriangulation.labelling_eq_relabel (π := fun _ => π) (π' := fun _ => π * σ.1) (σ := fun _ => σ)
    (fun _ => rfl) t

/-- Property. A colouring admissible for `X` has finitely many states, and other directions and
representatives have as many, with the colours on each edge the same or, where it is reversed,
dual up to isomorphism. -/
theorem states_change {Φ : H.Colouring G} (hΦ : Φ.IsAdmissible X) (ε ε' : H.EdgeDirection)
    (A A' : RepresentativeSystem k 𝒞 X) :
    (H.states Φ ε A).Finite ∧ ∀ c ∈ H.states Φ ε A, ∃! c', c' ∈ H.states Φ ε' A' ∧
      ∀ e, Nonempty
        ((bif HTriangulation.edgeReversed ε ε' e then ((c e)ᘁ : C) else c e) ≅ c' e) := by
  obtain ⟨_, hC⟩ := A.exists_isRelativeSpherical
  refine ⟨H.states_finite hΦ ε A, fun c hc => ?_⟩
  obtain ⟨c', hc', hi⟩ :=
    HTriangulation.exists_stateChange (A' := A') (ε' := ε') hC hΦ hc
  exact ⟨c', ⟨hc', hi⟩, fun c'' ⟨hc'', hi'⟩ =>
    HTriangulation.eq_of_mem_states hc'' hc' fun e => ⟨(hi' e).some.symm ≪≫ (hi e).some⟩⟩

omit [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] [MonoidalPreadditive C] in
/-- Property. A class with a representative has an admissible one when `X` is small. -/
theorem exists_admissible_representative (hX : IsSmallSymmetric X) (Φ : H.Colouring G)
    (φ : FirstCohomologyClass M G) (h : Φ.Represents φ) :
    ∃ Φ' : H.Colouring G, Φ'.IsAdmissible X ∧ Φ'.Represents φ :=
  HTriangulation.Colouring.exists_isAdmissible_of_represents hX h

/-- Property. As soon as one of the three colours is generic simple, the pairing is invariant under
turning both vertices and is symmetric. -/
theorem thetaPairing_symmetries (hC : IsAmbidextrousSpherical k 𝒞 X d) {e₁ e₂ e₃ : C × Bool}
    (h : IsGenericSimple k 𝒞 X e₁.1 ∨ IsGenericSimple k 𝒞 X e₂.1 ∨ IsGenericSimple k 𝒞 X e₃.1)
    (x : 𝟙_ C ⟶ rowObj (endRow id [e₁, e₂, e₃]))
    (y : 𝟙_ C ⟶ rowObj (endRow id [flipEnd e₃, flipEnd e₂, flipEnd e₁])) :
    thetaPairing k (IsGenericSimple k 𝒞 X) d (turnEnds x) (turnEnds (turnEnds y)) =
        thetaPairing k (IsGenericSimple k 𝒞 X) d x y ∧
      thetaPairing k (IsGenericSimple k 𝒞 X) d x y =
        thetaPairing k (IsGenericSimple k 𝒞 X) d y (x ≫ eqToHom (congrArg
          (fun l => rowObj (endRow id l)) (by simp [flipEnd] : [e₁, e₂, e₃] =
            [flipEnd (flipEnd e₁), flipEnd (flipEnd e₂), flipEnd (flipEnd e₃)]))) :=
  ⟨hC.isPairwiseAmbidextrous.thetaPairing_turnEnds_of_or x y h,
    hC.isPairwiseAmbidextrous.thetaPairing_comm_of_or x y h⟩

/-- Property. The cut is free: the pairing may also be cut at the second edge when its colour is
generic simple, whatever the other two. -/
theorem thetaPairing_cut_free (hC : IsAmbidextrousSpherical k 𝒞 X d) {e₁ e₂ e₃ : C × Bool}
    (h₂ : IsGenericSimple k 𝒞 X e₂.1) (x : 𝟙_ C ⟶ rowObj (endRow id [e₁, e₂, e₃]))
    (y : 𝟙_ C ⟶ rowObj (endRow id [flipEnd e₃, flipEnd e₂, flipEnd e₁])) :
    thetaPairing k (IsGenericSimple k 𝒞 X) d x y =
      (thetaGraph e₂ e₃ e₁ (turnEnds x) (turnEnds (turnEnds y))).cutValue k d := by
  rw [← hC.isPairwiseAmbidextrous.thetaPairing_turnEnds_of_or x y (.inr (.inl h₂)), thetaPairing,
    if_pos h₂]

/-- Value. The pairing computes composites: for a simple object `U` of `I₀`, the number of
`p : V ⊗ W ⟶ U` and `i : U ⟶ V ⊗ W` times the identity of `U` is `d(U)` times `i ≫ p`. -/
theorem thetaPairing_smul_id (I₀ : ObjectProperty C) (d : C → k) {U V W : C} (hU : I₀ U)
    (hs : ModifiedTrace.IsSimple k U) (p : V ⊗ W ⟶ U) (i : U ⟶ V ⊗ W) :
    thetaPairing k I₀ d (mergeVector p) (splitVector i) • 𝟙 U = d U • (i ≫ p) := by
  have hp : SpineCalculus.mergeVertex (Vᘁ : C) (Wᘁ : C) (mergeVector p) = p :=
    (congrArg (tensorRightHomEquiv V W (Wᘁ : C) U).symm
      ((splitEquiv k V).apply_symm_apply _)).trans (Equiv.symm_apply_apply _ _)
  refine (congrArg (· • 𝟙 U) (SpineCalculus.thetaPairing_eq_bends I₀ d (U, true) (W, false)
    (V, false) hU (mergeVector p) (splitVector i))).trans ?_
  rw [mul_smul]
  exact congrArg (d U • ·) ((congrArg (fun h : U ⟶ U => endScalar k h • 𝟙 U)
    (congrArg₂ CategoryStruct.comp ((splitEquiv k U).apply_symm_apply i) hp)).trans
      (hs.endScalar_smul_id_eq _))

/-- Property. Dual bases resolve the identity of a product of generic degree: it is the sum over the
representatives `U` of `d(U)` times the composites of the dual vectors. -/
theorem exists_dual_finsum_eq_id (hC : IsAmbidextrousSpherical k 𝒞 X d)
    (A : RepresentativeSystem k 𝒞 X) {g : G} (hg : g ∉ X) {V W : C} (h : 𝒞 g (V ⊗ W)) :
    ∃ (n : A.reps g → ℕ) (p : ∀ U, Fin (n U) → (V ⊗ W ⟶ U.1))
      (i : ∀ U, Fin (n U) → (U.1 ⟶ V ⊗ W)),
      (∀ U r s, thetaPairing k (IsGenericSimple k 𝒞 X) d (mergeVector (p U r))
        (splitVector (i U s)) = if r = s then 1 else 0) ∧
      ∑ᶠ U, d U.1 • ∑ r, p U r ≫ i U r = 𝟙 (V ⊗ W) := by
  have hU : ∀ U : A.reps g, IsGenericSimple k 𝒞 X U.1 := fun U =>
    ⟨(A.mem g U.1 U.2).2, g, hg, (A.mem g U.1 U.2).1⟩
  let D := fun U : A.reps g => (SpineCalculus.exists_dualBases_of_generic hC (hU U) hg h).some
  refine ⟨fun U => (D U).card, fun U => (D U).out, fun U => (D U).into, fun U r s => ?_, ?_⟩
  · refine (hU U).1.1 ((thetaPairing_smul_id _ d (hU U) (hU U).1 _ _).trans ?_)
    have h1 := (D U).value_comp s r
    rw [SpineCalculus.value_eq_endScalar] at h1
    simp only [eq_comm (a := r), ← h1, mul_smul, (hU U).1.endScalar_smul_id_eq]
  · have := (A.finite g hg).fintype
    rw [finsum_eq_sum_of_fintype]
    refine SpineCalculus.sum_dualBases_of_generic hC hg h ⟨fun U => A.mem g U.1 U.2,
      fun U U' hne => ⟨fun e => hne (Subtype.ext (A.eq_of_iso g _ U.2 _ U'.2 e))⟩,
      fun V hV hs => ?_⟩ D
    obtain ⟨U, hU, e⟩ := A.exists_iso g hg V hV hs
    exact ⟨⟨U, hU⟩, e⟩

/-- The morphisms from a member to an object of its degree have finite dimension. -/
theorem finite_hom (A : RepresentativeSystem k 𝒞 X) {g : G} (hg : g ∉ X) {V W : C}
    (hV : V ∈ A.reps g) (hW : 𝒞 g W) : Module.Finite k (V ⟶ W) := by
  obtain ⟨n, S, c, rfl, ⟨hl⟩, hS⟩ := A.exists_decomposition g hg W hW
  have : ∀ i, Module.Finite k (V ⟶ S i) := fun i => by
    by_cases h : V = S i
    · rw [← h]
      exact Module.Finite.of_surjective (LinearMap.toSpanSingleton k _ (𝟙 V)) (A.mem g V hV).2.2
    · have : Subsingleton (V ⟶ S i) := subsingleton_of_forall_eq 0 (A.hom_eq_zero g V hV _ (hS i) h)
      infer_instance
  refine Module.Finite.of_injective (LinearMap.pi fun i => Linear.rightComp k V (c.π i))
    fun f f' hf => ?_
  rw [← Category.comp_id f, ← Category.comp_id f', ← IsBilimit.total hl, Preadditive.comp_sum,
    Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun i _ => by
    simpa using congrArg (· ≫ c.ι i) (congrFun hf i)

/-- Property. In the Grothendieck ring the sums of the representatives with their weights are
multiplicative: `b_{g₁} b_{g₂}` and `b_{g₁ + g₂}` contain every object `Z` equally often. -/
theorem weight_product (hb : IsStateSumWeight k 𝒞 X b) (A : RepresentativeSystem k 𝒞 X) {g₁ g₂ : G}
    (h₁ : g₁ ∉ X) (h₂ : g₂ ∉ X) (h : g₁ + g₂ ∉ X) {Z : C} (hZ : 𝒞 (g₁ + g₂) Z) :
    ∑ V₁ ∈ (A.finite g₁ h₁).toFinset, ∑ V₂ ∈ (A.finite g₂ h₂).toFinset,
        b V₁ * b V₂ * (Module.finrank k (Z ⟶ V₁ ⊗ V₂) : k) =
      ∑ V ∈ (A.finite (g₁ + g₂) h).toFinset, b V * (Module.finrank k (Z ⟶ V) : k) := by
  classical
  obtain ⟨_, hC⟩ := A.exists_isRelativeSpherical
  obtain ⟨n, W, c, rfl, ⟨hl⟩, hW⟩ := A.exists_decomposition _ h Z hZ
  have hsum : ∀ Y : C, 𝒞 (g₁ + g₂) Y →
      Module.finrank k (c.pt ⟶ Y) = ∑ i, Module.finrank k (W i ⟶ Y) := by
    intro Y hY
    have := fun i => finite_hom A h (hW i) hY
    rw [← Module.finrank_pi_fintype k]
    refine (LinearEquiv.ofBijective (LinearMap.pi fun i => Linear.leftComp k Y (c.ι i))
      ⟨fun f f' hf => ?_, fun F => ⟨∑ j, c.π j ≫ F j, funext fun i => ?_⟩⟩).finrank_eq
    · rw [← Category.id_comp f, ← Category.id_comp f', ← IsBilimit.total hl,
        Preadditive.sum_comp, Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Category.assoc, Category.assoc]
      exact congrArg (c.π i ≫ ·) (congrFun hf i)
    · change c.ι i ≫ ∑ j, c.π j ≫ F j = F i
      rw [Preadditive.comp_sum, Finset.sum_eq_single i]
      · rw [← Category.assoc, bicone_ι_π_self, Category.id_comp]
      · intro j _ hj
        rw [← Category.assoc, bicone_ι_π_ne _ hj.symm, zero_comp]
      · simp
  have hone : ∀ i, ∀ V ∈ A.reps (g₁ + g₂),
      Module.finrank k (W i ⟶ V) = if V = W i then 1 else 0 := by
    intro i V hV
    split_ifs with he
    · subst he
      exact (LinearEquiv.ofBijective (LinearMap.toSpanSingleton k _ (𝟙 (W i)))
        (A.mem _ _ hV).2).finrank_eq.symm.trans (Module.finrank_self k)
    · have : Subsingleton (W i ⟶ V) := ⟨fun f f' => by
        rw [A.hom_eq_zero _ _ (hW i) _ hV (Ne.symm he) f,
          A.hom_eq_zero _ _ (hW i) _ hV (Ne.symm he) f']⟩
      exact Module.finrank_zero_of_subsingleton
  calc
    _ = ∑ V₁ ∈ (A.finite g₁ h₁).toFinset, ∑ V₂ ∈ (A.finite g₂ h₂).toFinset,
        ∑ i, b V₁ * b V₂ * (Module.finrank k (W i ⟶ V₁ ⊗ V₂) : k) := by
      refine Finset.sum_congr rfl fun V₁ hV₁ => Finset.sum_congr rfl fun V₂ hV₂ => ?_
      rw [hsum _ (hC.grading.tensor_mem
        (A.mem _ _ ((A.finite g₁ h₁).mem_toFinset.1 hV₁)).1
        (A.mem _ _ ((A.finite g₂ h₂).mem_toFinset.1 hV₂)).1), Nat.cast_sum, Finset.mul_sum]
    _ = ∑ i, b (W i) := by
      simp only [hb.fusion A g₁ g₂ h₁ h₂ h _ (hW _)]
      exact (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm
    _ = _ := by
      refine Eq.trans ?_ (Finset.sum_congr rfl fun V hV => by
        rw [hsum V (A.mem _ _ ((A.finite _ h).mem_toFinset.1 hV)).1, Nat.cast_sum,
          Finset.mul_sum])
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single (W i)]
      · simp [hone i _ (hW i)]
      · intro V hV hne
        simp [hone i V ((A.finite _ h).mem_toFinset.1 hV), hne]
      · exact fun hn => absurd ((A.finite _ h).mem_toFinset.2 (hW i)) hn

/-- Value. Dual bases have as many vectors at a face as its multiplicity space has dimensions. -/
theorem faceBases_dim (hC : IsAmbidextrousSpherical k 𝒞 X d) {c : H.tri.Edge → C}
    (hc : ∀ e, IsGenericSimple k 𝒞 X (c e)) {ε : H.EdgeDirection}
    {π : H.tri.Tet → Equiv.Perm (Fin 4)} (B : H.FaceBases k 𝒞 X d c ε π) {f : H.tri.Face}
    {t : H.tri.Tet} {τ : alternatingGroup (Fin 4)}
    (h : H.tri.side (f, false) = (t, π t (τ.1 0))) :
    B.dim f = Module.finrank k ((H.labelling c ε t (π t)).multiplicitySpace τ) :=
  dim_eq_finrank hC B h fun _ _ _ => hc _

/-- Property. On a good triple the pairing is non-degenerate on the left. -/
theorem thetaPairing_separatingLeft (hC : IsAmbidextrousSpherical k 𝒞 X d) {e₁ e₂ e₃ : C × Bool}
    (h₁ : IsGenericSimple k 𝒞 X e₁.1) {g : G} (hg : g ∉ X)
    (hP : 𝒞 g (signedEnd id (flipEnd e₃) ⊗ signedEnd id (flipEnd e₂)))
    (x : 𝟙_ C ⟶ rowObj (endRow id [e₁, e₂, e₃]))
    (h : ∀ y, thetaPairing k (IsGenericSimple k 𝒞 X) d x y = 0) : x = 0 := by
  obtain ⟨n, bx, bt, -, hx, -⟩ := hC.exists_thetaDualBases h₁ hg hP
  rw [hx x]
  simp [h]

/-- Property. On a good triple the pairing is non-degenerate on the right. -/
theorem thetaPairing_separatingRight (hC : IsAmbidextrousSpherical k 𝒞 X d) {e₁ e₂ e₃ : C × Bool}
    (h₁ : IsGenericSimple k 𝒞 X e₁.1) {g : G} (hg : g ∉ X)
    (hP : 𝒞 g (signedEnd id (flipEnd e₃) ⊗ signedEnd id (flipEnd e₂)))
    (y : 𝟙_ C ⟶ rowObj (endRow id [flipEnd e₃, flipEnd e₂, flipEnd e₁]))
    (h : ∀ x : 𝟙_ C ⟶ rowObj (endRow id [e₁, e₂, e₃]),
      thetaPairing k (IsGenericSimple k 𝒞 X) d x y = 0) : y = 0 := by
  obtain ⟨n, bx, bt, -, -, hy⟩ := hC.exists_thetaDualBases h₁ hg hP
  rw [hy y]
  simp [h]

variable {H} [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
  {o : Manifold.Orientation (𝓡 3) M} {Φ : H.Colouring G}

/-- Property. For an admissible colouring all directions, positive numberings and representatives
are part of auxiliary choices: every state has dual bases at the faces. -/
theorem exists_choices (hC : IsAmbidextrousSpherical k 𝒞 X d) (hΦ : Φ.IsAdmissible X)
    (ε : H.EdgeDirection) {π : H.tri.Tet → Equiv.Perm (Fin 4)}
    (hπ : H.tri.IsPositiveNumbering o π) (A : RepresentativeSystem k 𝒞 X) :
    ∃ s : Choices o 𝒞 X d Φ, s.dir = ε ∧ s.num = π ∧ s.system = A :=
  ⟨⟨ε, π, hπ, A, fun _ hc => (HTriangulation.nonempty_faceBases hC hΦ hπ hc).some⟩, rfl, rfl, rfl⟩

end Properties

/-! ### The lemmas of the source, and the 3-sphere -/

section Invariance

open SpineCalculus

universe w₁ w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {G : Type w₁} [AddCommGroup G] {𝒞 : G → ObjectProperty C} {X : Set G}
  {d b : C → k}

section General

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {L L' : Set M}

/-- Property. A coboundary does not change the state sum: two admissible colourings whose values
differ by the coboundary of a function `c` on the vertices have the same. -/
theorem stateSum_coboundary (hC : IsAmbidextrousSpherical k 𝒞 X d)
    (hb : IsStateSumWeight k 𝒞 X b) {H : HTriangulation M L} {Φ Φ' : H.Colouring G} (hΦ : Φ.IsAdmissible X)
    (hΦ' : Φ'.IsAdmissible X) (c : M → G)
    (h : ∀ t x y, Φ'.value t x y = Φ.value t x y + (c (QuantumHyperbolic.corner H.tri
      H.quasiRegular.1 t y) - c (QuantumHyperbolic.corner H.tri H.quasiRegular.1 t x)))
    (s : Choices o 𝒞 X d Φ) (s' : Choices o 𝒞 X d Φ') :
    s.stateSum hC.1 hb hΦ = s'.stateSum hC.1 hb hΦ' :=
  FurtherTheory.stateSum_eq_of_coboundary hC hb c h hΦ hΦ' s.positive s'.positive s.bases s'.bases

/-- Property. The state sum does not depend on the auxiliary choices. -/
theorem stateSum_auxiliary (hC : IsAmbidextrousSpherical k 𝒞 X d)
    (hb : IsStateSumWeight k 𝒞 X b) {H : HTriangulation M L} {Φ : H.Colouring G}
    (hΦ : Φ.IsAdmissible X) (s s' : Choices o 𝒞 X d Φ) :
    s.stateSum hC.1 hb hΦ = s'.stateSum hC.1 hb hΦ :=
  stateSum_coboundary hC hb hΦ hΦ 0 (fun _ _ _ => by simp) s s'

/-- Property. One move keeps the state sum: admissible colourings of one class on two
H-triangulations that differ by a 2–3 move, a lune move or a bubble move have the same. -/
theorem stateSum_move (hC : IsAmbidextrousSpherical k 𝒞 X d) (hb : IsStateSumWeight k 𝒞 X b)
    {H : HTriangulation M L} {H' : HTriangulation M L'} (h : Nonempty (TwoThreeHMove H H') ∨
      Nonempty (LuneHMove H H') ∨ Nonempty (BubbleHMove H H')) (φ : FirstCohomologyClass M G)
    {Φ : H.Colouring G} {Φ' : H'.Colouring G} (hr : Φ.Represents φ) (hr' : Φ'.Represents φ)
    (hΦ : Φ.IsAdmissible X) (hΦ' : Φ'.IsAdmissible X) (s : Choices o 𝒞 X d Φ)
    (s' : Choices o 𝒞 X d Φ') : s.stateSum hC.1 hb hΦ = s'.stateSum hC.1 hb hΦ' :=
  FurtherTheory.stateSum_eq_of_move hC hb (.inr h) hr hr' hΦ hΦ' s.positive s'.positive s.bases
    s'.bases

end General

/-- The double of a tetrahedron is glued by the identity. -/
def doubledTetrahedron : FurtherTheory.DoubledTetrahedron hTri where
  tet := Equiv.refl Bool
  face := Equiv.refl (Fin 4)
  side_eq _ _ := rfl
  perm_eq _ := rfl
  link_iff a b hab := by
    rw [edgeOf_eq hab.ne]
    change InCycle ⟨{a, b}, Finset.card_pair hab.ne⟩ ↔ _
    revert a b
    decide

/-- Value. In an ambidextrous relative spherical category with a weight `b` the state sum of the
3-sphere with the unknot, by the double of a tetrahedron, is the sum of `b(V)²` over the
representatives `V` of one degree, for every admissible colouring and all choices. -/
theorem stateSum_sphere (hC : IsAmbidextrousSpherical k 𝒞 X d) (hb : IsStateSumWeight k 𝒞 X b)
    {o : Manifold.Orientation (𝓡 3) Space} {Φ : hTri.Colouring G} (hΦ : Φ.IsAdmissible X)
    (s : Choices o 𝒞 X d Φ) : s.stateSum hC.1 hb hΦ =
      ∑ V ∈ (s.system.finite (Φ.value false 1 0) (hΦ _ 1 0 (by decide))).toFinset, b V ^ 2 :=
  doubledTetrahedron.stateSum_eq s.positive hC hb Φ hΦ
    s.dir s.system s.bases

end Invariance

section Classical

/-- Classical case. Let the simple objects of a finite semisimple spherical category of dimension
`K ≠ 0` have degrees in a finite group `G`, every degree occurring. With the dimensions and the
weight `|G| dim V / K` the state sum of the 3-sphere with the unknot is `|G| / K`. For the trivial
group this is `K⁻¹`, the Turaev–Viro number of the 3-sphere. -/
theorem stateSum_classical (k : Type) [Field k] {C : Type 1} [Category.{0} C] [MonoidalCategory C]
    [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [IsAdditiveSpherical k C] (hC : IsFiniteSemisimpleSpherical k C)
    (hK : IsAdditiveSpherical.categoryDim k C ≠ 0) {G : Type} [AddCommGroup G] [Finite G]
    {𝒞 : G → ObjectProperty C} (h𝒞 : IsGrading 𝒞)
    (hdeg : ∀ V : C, ModifiedTrace.IsSimple k V → ∃ g, 𝒞 g V)
    (hne : ∀ g, ∃ V, 𝒞 g V ∧ ModifiedTrace.IsSimple k V) {o : Manifold.Orientation (𝓡 3) Space}
    {Φ : hTri.Colouring G} (hΦ : Φ.IsAdmissible ∅) (s : Choices o 𝒞 ∅ (scalarDim k) Φ) :
    ∃ (h : IsRelativeSpherical k 𝒞 ∅ (scalarDim k)) (hb : IsStateSumWeight k 𝒞 ∅
        fun V => Nat.card G * scalarDim k V / IsAdditiveSpherical.categoryDim k C),
      s.stateSum h hb hΦ = Nat.card G / IsAdditiveSpherical.categoryDim k C := by
  have h := FurtherTheory.GradedSpherical.card_mul_sum_eq hC.1 h𝒞 hdeg s.system hne
    (Φ.value false 1 0)
  have h'' := FurtherTheory.GradedSpherical.isRelativeSpherical
    (SphericalSanity.isRelativeSpherical_of_isFiniteSemisimpleSpherical k hC) h𝒞 hdeg
  refine ⟨h''.1, FurtherTheory.GradedSpherical.isStateSumWeight hC.1 h𝒞 hdeg hne hK, ?_⟩
  rw [stateSum_sphere h'']
  simp only [div_pow, mul_pow, ← Finset.sum_div, ← Finset.mul_sum]
  field_simp
  linear_combination (Nat.card G : k) * h

end Classical

section Multiplicities

open FurtherTheory

/-- The colouring by the differences of `0, 0, 1, 2` modulo three. -/
def moduloThree : hTri.Colouring (ZMod 3) where
  value _ a b := (![0, 0, 1, 2] : Fin 4 → ZMod 3) b - (![0, 0, 1, 2] : Fin 4 → ZMod 3) a
  value_perm _ _ _ _ _ := rfl
  value_add _ _ _ _ := by ring

theorem moduloThree_isAdmissible : moduloThree.IsAdmissible ∅ := fun _ _ _ _ => Set.notMem_empty _

/-- Dual bases for a state of this colouring in the representations of the Heisenberg group. -/
abbrev HeisenbergBases (c : hTri.tri.Edge → HeisenbergRep) : Type :=
  hTri.FaceBases ℂ HeisenbergRep.degree ∅ (scalarDim ℂ) c upward numbering

/-- The state sum of this colouring for the dimension and the weight `b`. -/
def heisenbergSum (hC : IsRelativeSpherical ℂ HeisenbergRep.degree ∅ (scalarDim ℂ))
    {b : HeisenbergRep → ℂ} (hb : IsStateSumWeight ℂ HeisenbergRep.degree ∅ b)
    (A : RepresentativeSystem ℂ HeisenbergRep.degree ∅)
    (B : ∀ c ∈ hTri.states moduloThree upward A, HeisenbergBases c) : ℂ :=
  hTri.stateSum (Manifold.sphereOrientation 3) (scalarDim ℂ) b moduloThree moduloThree_isAdmissible
    upward numbering numbering_isPositive A B

/-- Example. A face may have several dual vectors. The complex representations of the Heisenberg
group of order `27`, with the degrees in `ℤ/3` in which its centre acts, are relative spherical and
ambidextrous, and a ninth of the dimension is a weight. For the colouring by the differences of
`0, 0, 1, 2` every state has three dual vectors at the face opposite to the vertex `1`, and the
state sum of the 3-sphere with the unknot is `1/9` for all data. -/
theorem stateSum_heisenberg :
    ∃ (hC : IsAmbidextrousSpherical ℂ HeisenbergRep.degree ∅ (scalarDim ℂ))
      (hb : IsStateSumWeight ℂ HeisenbergRep.degree ∅ fun V => scalarDim ℂ V / 9),
      Nonempty (RepresentativeSystem ℂ HeisenbergRep.degree ∅) ∧
      ∀ A : RepresentativeSystem ℂ HeisenbergRep.degree ∅,
        (∀ c ∈ hTri.states moduloThree upward A, Nonempty (HeisenbergBases c)) ∧
        ∀ B, (∀ c hc, (B c hc).dim (1 : Fin 4) = 3) ∧ heisenbergSum hC.1 hb A B = 1 / 9 := by
  have hC := GradedSpherical.isRelativeSpherical
    (SphericalSanity.isRelativeSpherical_of_isFiniteSemisimpleSpherical ℂ
      HeisenbergRep.isFiniteSemisimpleSpherical)
    HeisenbergRep.isGrading HeisenbergRep.exists_degree
  have hb := HeisenbergRep.isStateSumWeight
  have hΦ := moduloThree_isAdmissible
  refine ⟨hC, hb, hC.1.nonempty_representativeSystem,
    fun A => ⟨fun c hc => HTriangulation.nonempty_faceBases hC hΦ numbering_isPositive hc, fun B =>
      ⟨fun c hc => ?_, ?_⟩⟩⟩
  · have hmem {a b : Fin 4} (h : a ≠ b) := HTriangulation.endBetween_mem hC hΦ hc false h
    have hs {a b : Fin 4} (h : a ≠ b) := (hC.isPairwiseAmbidextrous.signedEnd (hmem h).1).1.1
    refine (dim_eq_finrank hC (B c hc) (side_baseFrame 1 false) fun a b h =>
      HTriangulation.isGenericSimple_of_mem_states hΦ hc _).trans ?_
    refine (congrArg (fun l => Module.finrank ℂ (𝟙_ HeisenbergRep ⟶ rowObj (endRow id l)))
      (HTriangulation.labelling_ends _)).trans ?_
    refine HeisenbergRep.finrank_eq_three A ?_ ?_ ?_ ?_ ⟨(hmem _).2, hs _⟩ ⟨(hmem _).2, hs _⟩
      ⟨(hmem _).2, hs _⟩
    all_goals decide
  · refine (stateSum_sphere hC hb hΦ ⟨upward, numbering, numbering_isPositive, A, B⟩).trans ?_
    simp only [div_pow, ← Finset.sum_div]
    refine (congrArg (· / (9 : ℂ) ^ 2) (HeisenbergRep.sum_sq_eq_nine A _)).trans ?_
    norm_num

end Multiplicities

section WeightModules

open QuantumGroup QuantumGroup.SemiRestricted

/-- The integral degrees. -/
abbrev integral : Set (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :=
  Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))

/-- A colouring of the double by degrees that are not integral. -/
def imaginaryColouring : hTri.Colouring (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) where
  value _ a b :=
    (((potential b - potential a : ℤ) * Complex.I : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
  value_perm _ _ _ _ _ := rfl
  value_add _ a b c := by
    rw [← QuotientAddGroup.mk_add, ← add_mul, ← Int.cast_add, sub_add_sub_comm,
      add_comm (potential b), add_sub_add_right_eq_sub]

/-- Example. It is admissible for the integral degrees as `X`. -/
theorem imaginaryColouring_isAdmissible : imaginaryColouring.IsAdmissible integral := by
  rintro t a b h ⟨n, hn⟩
  have hne : ∀ a b : Fin 4, a ≠ b → potential b - potential a ≠ 0 := by decide
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 hn)
  have h' := congrArg Complex.im hm
  simp at h'
  exact hne a b h (by exact_mod_cast h'.symm)

/-- Example. The weight modules of quantum `sl(2)` at `q = exp (π i / r)` have systems of
representatives. Each has `r` modules in every degree that is not integral. -/
theorem weightModules_reps (r : ℕ) [NeZero r] :
    Nonempty (RepresentativeSystem ℂ (WeightRep.hasDegree r) integral) ∧
      ∀ A : RepresentativeSystem ℂ (WeightRep.hasDegree r) integral, ∀ g, g ∉ integral →
        (A.reps g).ncard = r := by
  obtain ⟨_, hC, -⟩ := WeightRep.exists_isRelativeSpherical (r := r)
  refine ⟨hC.nonempty_representativeSystem, fun A g hg => ?_⟩
  rw [Set.ncard_eq_toFinset_card _ (A.finite g hg), FurtherTheory.WeightModules.card_reps hg A]

/-- Example. The constant `r⁻²` is a weight on the weight modules of quantum `sl(2)` at
`q = exp (π i / r)`. -/
theorem isStateSumWeight_weightModules (r : ℕ) [NeZero r] :
    IsStateSumWeight ℂ (WeightRep.hasDegree r) integral fun _ => ((r : ℂ) ^ 2)⁻¹ :=
  FurtherTheory.WeightModules.isStateSumWeight

/-- Example. For the weight modules of quantum `sl(2)` at `q = exp (π i / r)`, with the weight
`b = r⁻²` and the modified dimension `d` of the typical modules, the state sum of the 3-sphere with
the unknot is `r⁻³`: for every admissible colouring there are choices, and all give it. -/
theorem stateSum_weightModules (r : ℕ) [NeZero r] :
    ∃ (d : WeightRep r → ℂ) (hC : IsRelativeSpherical ℂ (WeightRep.hasDegree r) integral d),
      (∀ α : ℂ, (∀ n : ℤ, α ≠ n) → d (WeightRep.typical r α) =
        (-1) ^ (r - 1) * r * CGP.qBrace r α / CGP.qBrace r (r * α)) ∧
      ∀ (Φ : hTri.Colouring (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) (hΦ : Φ.IsAdmissible integral),
        Nonempty (Choices (Manifold.sphereOrientation 3) (WeightRep.hasDegree r) integral d Φ) ∧
        ∀ s : Choices (Manifold.sphereOrientation 3) (WeightRep.hasDegree r) integral d Φ,
          s.stateSum hC (isStateSumWeight_weightModules r) hΦ = ((r : ℂ) ^ 3)⁻¹ := by
  obtain ⟨d, hC, hd⟩ := WeightRep.exists_isRelativeSpherical (r := r)
  obtain ⟨A⟩ := hC.nonempty_representativeSystem
  refine ⟨d, hC.1, hd, fun Φ hΦ =>
    ⟨(exists_choices hC hΦ upward numbering_isPositive A).nonempty, fun s => ?_⟩⟩
  have hr : (r : ℂ) ≠ 0 := NeZero.ne _
  rw [stateSum_sphere hC]
  simp only [Finset.sum_const, nsmul_eq_mul]
  rw [FurtherTheory.WeightModules.card_reps (hΦ _ 1 0 (by decide))]
  field_simp

end WeightModules

end

end TuraevViro.StateSumSanity
