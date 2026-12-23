import Canon.RepresentationTheory.GeometricLanglands.Betti.Verlinde
import Mathlib.Logic.Equiv.Fin.Rotate

universe w v u

open CategoryTheory Limits Pretriangulated ZeroObject AlgebraicGeometry

namespace CategoryTheory.ObjectProperty

variable {D : Type u} [Category.{v} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] {ι : Type w}

/-- A zero object of `P` is tilting (the empty filtrations). -/
theorem tilting_of_isZero (P : ObjectProperty D) (std costd : ι → D) {M : D} (hP : P M)
    (hM : IsZero M) : tilting P std costd M := by
  show P M ∧ (∃ n, filtrationOfLength std n M) ∧ ∃ n, filtrationOfLength costd n M
  exact ⟨hP, ⟨0, hM⟩, ⟨0, hM⟩⟩

/-- Each standard object `std w` has a standard filtration (of length one). -/
theorem filteredBy_self (std : ι → D) (w : ι) : filteredBy std (std w) := by
  show ∃ n, filtrationOfLength std n (std w)
  refine ⟨1, ?_⟩
  show ((filtrationOfLength std 0).extensionProduct (ofObj std)) (std w)
  exact (extensionProduct_iff _ _ _).2
    ⟨0, std w, 0, 𝟙 _, 0, contractible_distinguished₁ _, isZero_zero D, ofObj_apply std w⟩

/-- If all costandard objects vanish, every tilting object is zero. -/
theorem isZero_of_tilting_of_isZero_costd (P : ObjectProperty D) (std costd : ι → D)
    (hc : ∀ w, IsZero (costd w)) {M : D} (hM : tilting P std costd M) : IsZero M := by
  obtain ⟨-, -, n, hn⟩ := hM
  induction n generalizing M with
  | zero => exact hn
  | succ n ih =>
    change ((filtrationOfLength costd n).extensionProduct (ofObj costd)) M at hn
    obtain ⟨Y, Z, f, g, h, hT, hY, hZ⟩ := (extensionProduct_iff _ _ _).1 hn
    obtain ⟨w⟩ := hZ
    exact Triangle.isZero₂_of_isZero₁₃ _ hT (ih hY) (hc w)

end CategoryTheory.ObjectProperty

/-- A complex concentrated in one degree is a bounded object of `K(A)`. -/
theorem HomotopyCategory.bounded_singleFunctor {A : Type u} [Category.{v} A] [Preadditive A]
    [HasZeroObject A] (X : A) (n : ℤ) :
    HomotopyCategory.strictlyBounded A
      ((HomotopyCategory.quotient A _).obj ((CochainComplex.singleFunctor A n).obj X)) := by
  unfold HomotopyCategory.strictlyBounded
  exact ⟨n, n,
    inferInstanceAs (CochainComplex.IsStrictlyGE ((CochainComplex.singleFunctor A n).obj X) n),
    inferInstanceAs (CochainComplex.IsStrictlyLE ((CochainComplex.singleFunctor A n).obj X) n)⟩

namespace AlgebraicGeometry

/-- The triple `(c, c, 1)` in `S₃`, `c = finRotate 3` the rotation of order three. -/
def rotationTriple : pantsTriples (Equiv.Perm (Fin 3)) :=
  ⟨(finRotate 3, finRotate 3, 1),
    show Commute (finRotate 3) 1 ∧ Commute (finRotate 3) 1 from
      ⟨Commute.one_right _, Commute.one_right _⟩⟩

/-- The pair of pants imposes no relation between `a₁` and `a₂`: `((0 1), (1 2), 1)` is a point
of `Loc(P × S¹)` although `(0 1)` and `(1 2)` do not commute. -/
theorem mem_pantsTriples_swap :
    ¬ Commute (Equiv.swap (0 : Fin 3) 1) (Equiv.swap 1 2) ∧
      (Equiv.swap (0 : Fin 3) 1, Equiv.swap (1 : Fin 3) 2, (1 : Equiv.Perm (Fin 3))) ∈
        pantsTriples (Equiv.Perm (Fin 3)) :=
  ⟨fun h => absurd (congrArg (· 0) h.eq) (by decide),
    show Commute _ _ ∧ Commute _ _ from ⟨Commute.one_right _, Commute.one_right _⟩⟩

/-- Exclusion: the non-commuting pair `((0 1), (1 2))` of `S₃` is not a point of `Loc(T²)`. -/
theorem not_mem_commutingPairs_swap :
    (Equiv.swap (0 : Fin 3) 1, Equiv.swap (1 : Fin 3) 2) ∉
      commutingPairs (Equiv.Perm (Fin 3)) :=
  fun h => absurd (congrArg (· 0) (show Commute _ _ from h).eq) (by decide)

/-- Degenerate case: for the trivial group, `Loc(T²)` has a single point. -/
theorem subsingleton_commutingPairs_unit : Subsingleton (commutingPairs Unit) :=
  ⟨fun _ _ => Subtype.ext (Subsingleton.elim _ _)⟩

namespace TorusCharacterStack

/-- Gluing two loops of monodromy `c = finRotate 3` gives monodromy `c² = c⁻¹` along the
first loop, the second loop `1` unchanged. -/
theorem pantsOut_rotationTriple :
    ((((pantsOut (Equiv.Perm (Fin 3))).obj
      (ActionCategory.objEquiv _ _ rotationTriple)).back : commutingPairs _) :
        Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)) = ((finRotate 3).symm, 1) :=
  Prod.ext (show finRotate 3 * finRotate 3 = (finRotate 3).symm by decide) rfl

variable (Γ : Type u) [Group Γ]

/-- The triple `(1, a, b)` for a commuting pair `(a, b)`: the unit glued to the first boundary. -/
def unitTriple (x : commutingPairs Γ) : pantsTriples Γ :=
  ⟨(1, x.1.1, x.1.2),
    show Commute 1 x.1.2 ∧ Commute x.1.1 x.1.2 from ⟨Commute.one_left _, x.2⟩⟩

/-- Unit law on objects: for `(a, b)`, the triple `(1, a, b)` restricts on the first incoming
torus to the unit `(1, b)` and on the outgoing torus to `(a, b)`. -/
theorem pantsOut_unitTriple (x : commutingPairs Γ) :
    ((pantsIn Γ).obj (ActionCategory.objEquiv _ _ (unitTriple Γ x))).1 =
        (unitOut Γ).obj (ActionCategory.objEquiv _ _ x.1.2) ∧
      ((pantsOut Γ).obj (ActionCategory.objEquiv _ _ (unitTriple Γ x))).back = x :=
  ⟨rfl, Subtype.ext (Prod.ext (one_mul x.1.1) rfl)⟩

/-- The legs of the multiplication span on objects: its apex is `Loc(P × S¹)`, and a triple
`(a₁, a₂, b)` restricts to `((a₁, b), (a₂, b))` on the incoming tori and to `(a₁a₂, b)` on the
outgoing torus. -/
theorem torusPantsCorrespondence_map_obj (t : pantsTriples Γ) :
    (torusPantsCorrespondence Γ).obj WalkingSpan.zero =
        Cat.of (ActionCategory (ConjAct Γ) (pantsTriples Γ)) ∧
      ((((torusPantsCorrespondence Γ).map WalkingSpan.Hom.fst).toFunctor.obj
        (ActionCategory.objEquiv _ _ t) :
          ActionCategory (ConjAct Γ) (commutingPairs Γ) ×
            ActionCategory (ConjAct Γ) (commutingPairs Γ)).1.back : Γ × Γ) =
        (t.1.1, t.1.2.2) ∧
      ((((torusPantsCorrespondence Γ).map WalkingSpan.Hom.fst).toFunctor.obj
        (ActionCategory.objEquiv _ _ t) :
          ActionCategory (ConjAct Γ) (commutingPairs Γ) ×
            ActionCategory (ConjAct Γ) (commutingPairs Γ)).2.back : Γ × Γ) =
        (t.1.2.1, t.1.2.2) ∧
      ((((torusPantsCorrespondence Γ).map WalkingSpan.Hom.snd).toFunctor.obj
        (ActionCategory.objEquiv _ _ t) :
          ActionCategory (ConjAct Γ) (commutingPairs Γ)).back : Γ × Γ) =
        (t.1.1 * t.1.2.1, t.1.2.2) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The unit span on objects: its apex is `Loc(D² × S¹) = Γ // Γ`, its left leg goes to the
point, and its right leg sends `b` to the commuting pair `(1, b)`. -/
theorem torusUnitCorrespondence_map_obj (b : Γ) :
    (torusUnitCorrespondence Γ).obj WalkingSpan.zero = Cat.of (ActionCategory (ConjAct Γ) Γ) ∧
      (torusUnitCorrespondence Γ).obj WalkingSpan.left = Cat.of (Discrete PUnit) ∧
      ((((torusUnitCorrespondence Γ).map WalkingSpan.Hom.snd).toFunctor.obj
        (ActionCategory.objEquiv _ _ b) :
          ActionCategory (ConjAct Γ) (commutingPairs Γ)).back : Γ × Γ) = (1, b) :=
  ⟨rfl, rfl, rfl⟩

/-- The braiding of the pair of pants, on `Γ`-points: the half-twist exchanging the two incoming
boundaries, `(a₁, a₂, b) ↦ (a₁a₂a₁⁻¹, a₁, b)`. -/
def pantsBraiding :
    ActionCategory (ConjAct Γ) (pantsTriples Γ) ⥤ ActionCategory (ConjAct Γ) (pantsTriples Γ) :=
  ActionCategory.map (MonoidHom.id _)
    (fun t => ⟨(t.1.1 * t.1.2.1 * t.1.1⁻¹, t.1.1, t.1.2.2),
      show Commute _ _ ∧ Commute _ _ from
        ⟨(((t.2 : Commute t.1.1 t.1.2.2 ∧ Commute t.1.2.1 t.1.2.2).1.mul_left
          (t.2 : Commute t.1.1 t.1.2.2 ∧ Commute t.1.2.1 t.1.2.2).2).mul_left
            (t.2 : Commute t.1.1 t.1.2.2 ∧ Commute t.1.2.1 t.1.2.2).1.inv_left),
          (t.2 : Commute t.1.1 t.1.2.2 ∧ Commute t.1.2.1 t.1.2.2).1⟩⟩)
    (fun g t => Subtype.ext (Prod.ext
      (show (g • t.1.1) * (g • t.1.2.1) * (g • t.1.1)⁻¹ = g • (t.1.1 * t.1.2.1 * t.1.1⁻¹) by
        rw [smul_mul', smul_mul', smul_inv'])
      rfl))

/-- A morphism of an action groupoid, given by its label. -/
def actionHom {G X : Type*} [Group G] [MulAction G X] {x y : ActionCategory G X} (g : G)
    (h : g • x.back = y.back) : x ⟶ y :=
  ⟨g, h⟩

/-- Conjugating back: `(g a g⁻¹)⁻¹ g = g a⁻¹` in `ConjAct Γ`. -/
theorem toConjAct_inv_smul_mul (g : ConjAct Γ) (a : Γ) :
    ConjAct.toConjAct (g • a)⁻¹ * g = g * ConjAct.toConjAct a⁻¹ := by
  rw [ConjAct.smul_def]
  apply ConjAct.ofConjAct.injective
  simp only [map_mul, ConjAct.ofConjAct_toConjAct]
  group

/-- The braiding preserves the outgoing leg: `(a₁a₂a₁⁻¹) a₁ = a₁ a₂`. -/
def pantsBraidingCompPantsOutIso : pantsBraiding Γ ⋙ pantsOut Γ ≅ pantsOut Γ :=
  NatIso.ofComponents
    (fun x => Groupoid.isoEquivHom _ _ |>.symm <| actionHom 1 <| by
      rw [one_smul]
      exact Subtype.ext (Prod.ext (inv_mul_cancel_right _ _) rfl))
    (fun f => Subtype.ext <| by
      simp only [ActionCategory.comp_val]
      exact (one_mul (M := ConjAct Γ) _).trans (mul_one (M := ConjAct Γ) _).symm)

/-- The braiding exchanges the incoming legs: `σ ⋙ pantsIn ≅ pantsIn ⋙ Prod.swap`; on the first
factor `(a₁a₂a₁⁻¹, b) ≅ (a₂, b)` is conjugation by `a₁⁻¹` (`a₁` commutes with `b`). -/
def pantsBraidingCompPantsInIso :
    pantsBraiding Γ ⋙ pantsIn Γ ≅ pantsIn Γ ⋙ CategoryTheory.Prod.swap _ _ :=
  NatIso.ofComponents
    (fun x => Groupoid.isoEquivHom _ _ |>.symm
      ⟨actionHom (ConjAct.toConjAct x.back.1.1⁻¹) <| by
        refine Subtype.ext (Prod.ext ?_ ?_)
        · show ConjAct.toConjAct x.back.1.1⁻¹ • (x.back.1.1 * x.back.1.2.1 * x.back.1.1⁻¹) =
            x.back.1.2.1
          rw [ConjAct.smul_def, ConjAct.ofConjAct_toConjAct]
          group
        · show ConjAct.toConjAct x.back.1.1⁻¹ • x.back.1.2.2 = x.back.1.2.2
          rw [ConjAct.smul_def, ConjAct.ofConjAct_toConjAct, inv_inv,
            ((x.back.2 : Commute x.back.1.1 x.back.1.2.2 ∧ _).1.inv_left).eq, mul_assoc,
            inv_mul_cancel, mul_one],
        actionHom 1 (one_smul _ _)⟩)
    (fun {x y} f => by
      obtain ⟨g, hg⟩ := f
      have hy : y.back = g • x.back := hg.symm
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
      · simp only [prod_comp_fst, ActionCategory.comp_val]
        have e : y.back.1.1 = (show ConjAct Γ from g) • x.back.1.1 :=
          congrArg (fun t : pantsTriples Γ => t.1.1) hy
        exact (congrArg (fun a : Γ => ConjAct.toConjAct a⁻¹ * (show ConjAct Γ from g)) e).trans
          (toConjAct_inv_smul_mul Γ g x.back.1.1)
      · simp only [prod_comp_snd, ActionCategory.comp_val]
        exact (one_mul (M := ConjAct Γ) _).trans (mul_one (M := ConjAct Γ) _).symm)

/-- The `E₂` braiding on objects of the pair of pants: the half-twist
`σ : (a₁, a₂, b) ↦ (a₁a₂a₁⁻¹, a₁, b)` satisfies `σ ⋙ pantsOut ≅ pantsOut` and
`σ ⋙ pantsIn ≅ pantsIn ⋙ Prod.swap`. -/
theorem pantsBraiding_isos :
    Nonempty (pantsBraiding Γ ⋙ pantsOut Γ ≅ pantsOut Γ) ∧
      Nonempty (pantsBraiding Γ ⋙ pantsIn Γ ≅ pantsIn Γ ⋙ CategoryTheory.Prod.swap _ _) :=
  ⟨⟨pantsBraidingCompPantsOutIso Γ⟩, ⟨pantsBraidingCompPantsInIso Γ⟩⟩

end TorusCharacterStack

variable (Γ : Type u) [Group Γ]

/-- The empty set is proper over the second loop. -/
theorem isProperOverSecondLoop_empty [TopologicalSpace Γ] : IsProperOverSecondLoop Γ ∅ :=
  Topology.IsClosedEmbedding.isProperMap
    ⟨(Topology.IsOpenEmbedding.of_isEmpty _).toIsEmbedding,
      by rw [Set.range_eq_empty]; exact isClosed_empty⟩

/-- The unit section `{(1, b)}` is proper over the second loop: restriction to that loop is a
homeomorphism from it to `Γ`. -/
theorem isProperOverSecondLoop_unitSection [TopologicalSpace Γ] :
    IsProperOverSecondLoop Γ {z | z.1.1 = 1} := by
  let e : {z : commutingPairs Γ | z.1.1 = 1} ≃ₜ Γ :=
    { toFun := fun z => z.1.1.2
      invFun := fun b => ⟨⟨(1, b), Commute.one_left b⟩, rfl⟩
      left_inv := fun z => Subtype.ext (Subtype.ext (Prod.ext z.2.symm rfl))
      right_inv := fun _ => rfl
      continuous_toFun :=
        continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
      continuous_invFun :=
        ((continuous_const.prodMk continuous_id).subtype_mk _).subtype_mk _ }
  exact e.isProperMap

/-- The fibre `{(a, 1)}` over the unit of the second loop is not proper over it, unless `Γ` is
compact. -/
theorem not_isProperOverSecondLoop_unitFibre [TopologicalSpace Γ] [NoncompactSpace Γ] :
    ¬ IsProperOverSecondLoop Γ {z | z.1.2 = 1} := by
  intro h
  have hc := (h.isCompact_preimage (isCompact_singleton (x := 1))).image (continuous_fst.comp
    (continuous_subtype_val.comp continuous_subtype_val))
  refine noncompact_univ Γ (hc.of_isClosed_subset isClosed_univ fun a _ => ?_)
  exact ⟨⟨⟨(a, 1), Commute.one_right a⟩, rfl⟩, rfl, rfl⟩

open Filter Topology in
/-- A closed set covered by two sets proper over the second loop is proper over the second loop:
an ultrafilter on it lies on one of the two pieces, converges there, and its limit lies in the
closed set. -/
theorem isProperOverSecondLoop_of_subset_union [TopologicalSpace Γ]
    {Z A B : Set (commutingPairs Γ)} (hZ : IsClosed Z) (hZAB : Z ⊆ A ∪ B)
    (hA : IsProperOverSecondLoop Γ A) (hB : IsProperOverSecondLoop Γ B) :
    IsProperOverSecondLoop Γ Z := by
  have key : ∀ {C : Set (commutingPairs Γ)}, IsProperOverSecondLoop Γ C →
      ∀ (𝒰 : Ultrafilter Z) (y : Γ), Tendsto (fun z : Z => (z.1.1 : Γ × Γ).2) 𝒰 (𝓝 y) →
      C ∈ 𝒰.map Subtype.val → ∃ x : Z, (x.1.1 : Γ × Γ).2 = y ∧ (𝒰 : Filter Z) ≤ 𝓝 x := by
    intro C hC 𝒰 y hy hmem
    have hrange : Set.range (Subtype.val : C → commutingPairs Γ) ∈ 𝒰.map Subtype.val := by
      rwa [Subtype.range_coe]
    let 𝒱 : Ultrafilter C := (𝒰.map Subtype.val).comap Subtype.val_injective hrange
    have hV : Filter.map Subtype.val (𝒱 : Filter C) = Filter.map Subtype.val (𝒰 : Filter Z) := by
      rw [Ultrafilter.coe_comap, Filter.map_comap_of_mem hrange, Ultrafilter.coe_map]
    have hVy : Tendsto (fun c : C => (c.1.1 : Γ × Γ).2) 𝒱 (𝓝 y) := by
      change Tendsto ((fun z : commutingPairs Γ => (z.1 : Γ × Γ).2) ∘ Subtype.val)
        (𝒱 : Filter C) (𝓝 y)
      rw [Tendsto, ← Filter.map_map, hV, Filter.map_map]
      exact hy
    obtain ⟨c, hcy, hc⟩ := (isProperMap_iff_ultrafilter.1 hC).2 hVy
    have hle : Filter.map Subtype.val (𝒰 : Filter Z) ≤ 𝓝 c.1 :=
      hV ▸ (Filter.map_mono hc).trans continuous_subtype_val.continuousAt
    have hcZ : c.1 ∈ Z := hZ.mem_of_tendsto hle
      (Filter.Eventually.of_forall fun z : Z => z.2)
    refine ⟨⟨c.1, hcZ⟩, hcy, ?_⟩
    rw [nhds_subtype, ← Filter.map_le_iff_le_comap]
    exact hle
  refine isProperMap_iff_ultrafilter.2
    ⟨continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val), ?_⟩
  intro 𝒰 y hy
  have hAB : A ∪ B ∈ 𝒰.map Subtype.val :=
    Ultrafilter.mem_map.2 (Filter.Eventually.of_forall fun z : Z => hZAB z.2)
  rcases Ultrafilter.union_mem_iff.1 hAB with h | h
  · exact key hA 𝒰 y hy h
  · exact key hB 𝒰 y hy h

end AlgebraicGeometry
