import Canon.ClassicalLanglands.AlgebraicStack
import Canon.ClassicalLanglands.CoarseModuli
import Canon.Lemmas.StatementNotions.ModuliSpace.AffineLine
import Canon.Lemmas.StatementNotions.ModuliSpace.DualNumbers
import Canon.Lemmas.StatementNotions.ModuliSpace.MatrixFamily
import Canon.Lemmas.StatementNotions.ModuliSpace.ProjectiveSpace
import Canon.Lemmas.StatementNotions.ModuliSpace.TruthValue
import Canon.StatementNotions.ModuliSpace

/-!
# Tests for moduli spaces up to S-equivalence

* In a category fibred in groupoids all arrows are cartesian, so that nothing has to be asked there.
* S-equivalence is an equivalence relation, and S-equivalent objects have the same image in every
  scheme.  A coarse moduli space is a moduli space of a stack whose S-equivalent objects over
  algebraically closed fields are isomorphic.
* A scheme is the moduli space of the stack that it represents.
* Functions up to units, the families of points of the quotient of the affine line by scaling, have
  the point as moduli space: `0` and `1` are not isomorphic, but they are S-equivalent.
* The tuples of functions without common zeros, up to units, have projective space as moduli space.
* Of the S-equivalent pairs `(1, 0)` and `(0, 1)` neither is a degeneration of the other.
* Matrices up to conjugation are modules over the polynomial ring.  A module with a filtration is
  S-equivalent to the associated graded module, and two triangular matrices are S-equivalent if and
  only if the modules have the same composition factors.
* Moduli spaces are unique. The point is none for the stack represented by the dual numbers.
* The affine line is universal for itself as a single family, but its points are not objects then.
-/

noncomputable section

universe u v w

open CategoryTheory Limits AlgebraicGeometry

namespace StatementNotions.ModuliSpaceSanity

section General

variable {B : Scheme.{u}} {Y : Type w} [Category.{v} Y] {π : Y ⥤ Over B}

section SEquivalence

variable {K : Type u} [Field K] {b : Spec (CommRingCat.of K) ⟶ B}
  {x y : CostructuredArrow π (Over.mk b)}

/-- In a stack, where all arrows are cartesian, an object is a degeneration of another if and only
if it is a member of a family over an integral scheme that has an arrow to the other over a
non-empty open set. -/
theorem isDegeneration_iff [π.IsFiberedInGroupoids] [IsIso x.hom] [IsIso y.hom] :
    IsDegeneration x y ↔ ∃ (f u : CostructuredArrow π (Over.mk b)) (i : u ⟶ f) (_ : u ⟶ x)
      (_ : y ⟶ f), IsIntegral (π.obj f.left).left ∧ IsOpenImmersion (π.map i.left).left ∧
        Nonempty (π.obj u.left).left :=
  ⟨fun ⟨_, _, f, u, i, p, j, _, _, _, h⟩ => ⟨f, u, i, p, j, h⟩, fun ⟨f, u, i, p, j, h⟩ =>
    ⟨inferInstance, inferInstance, f, u, i, p, j, inferInstance, inferInstance, inferInstance, h⟩⟩

/-- S-equivalence is an equivalence relation. -/
theorem equivalence_isSEquivalent : Equivalence (IsSEquivalent (π := π) (b := b)) :=
  Relation.EqvGen.is_equivalence _

/-- An object over a field is a degeneration of every isomorphic one. -/
theorem isDegeneration_of_iso [IsIso x.hom] [IsIso y.hom] (e : y ≅ x) : IsDegeneration x y :=
  have : IsIso e.hom.left := inferInstance
  have : π.IsStronglyCartesian (π.map e.hom.left) e.hom.left :=
    Functor.IsStronglyCartesian.of_isIso π _ _
  isDegeneration_of_hom e.hom

/-- Isomorphic objects over a field are S-equivalent. -/
theorem isSEquivalent_of_iso [IsIso x.hom] [IsIso y.hom] (e : x ≅ y) : IsSEquivalent x y :=
  StatementNotions.isSEquivalent_of_iso e

/-- An object and its degenerations have the same image in every scheme. -/
theorem eq_of_isDegeneration (c : Cocone π) [IsIso x.hom] [IsIso y.hom] (h : IsDegeneration x y) :
    inv x.hom ≫ c.ι.app x.left = inv y.hom ≫ c.ι.app y.left :=
  StatementNotions.eq_of_isDegeneration c h

/-- S-equivalent objects have the same image in every scheme. -/
theorem eq_of_isSEquivalent (c : Cocone π) [IsIso x.hom] [IsIso y.hom] (h : IsSEquivalent x y) :
    inv x.hom ≫ c.ι.app x.left = inv y.hom ≫ c.ι.app y.left :=
  StatementNotions.eq_of_isSEquivalent c h

end SEquivalence

/-- A coarse moduli space is a moduli space of a stack whose S-equivalent objects over algebraically
closed fields are isomorphic. -/
theorem isCoarseModuliSpace_iff_isModuliSpace (c : Cocone π) :
    π.IsCoarseModuliSpace c.pt (fun y => c.ι.app y) ↔ IsModuliSpace c ∧
      ∀ (K : Type u) [Field K] [IsAlgClosed K] (b : Spec (CommRingCat.of K) ⟶ B)
        (x y : CostructuredArrow π (Over.mk b)) [IsIso x.hom] [IsIso y.hom],
        IsSEquivalent x y → Nonempty (x ≅ y) := by
  refine ⟨fun h => ⟨⟨?_, h.exists_lift, fun K _ _ b x y _ _ =>
      ⟨fun e => (h.nonempty_iso K b x y e).elim fun i => isSEquivalent_of_iso i,
        eq_of_isSEquivalent c⟩⟩,
      fun K _ _ b x y _ _ e => h.nonempty_iso K b x y (eq_of_isSEquivalent c e)⟩,
    fun h => ⟨c.w, fun N r hr => ?_, h.1.exists_lift, fun K _ _ b x y _ _ e =>
      h.2 K b x y (Iff.mp (h.1.eq_iff K ..) e)⟩⟩
  · choose d hd hu using fun s : Cocone π => h.universal s.pt (fun y => s.ι.app y) s.w
    exact ⟨{ desc := d, fac := hd, uniq := hu }⟩
  · obtain ⟨l⟩ := h.1.nonempty_isColimit
    let s : Cocone π := ⟨N, { app := r, naturality := fun a b f => by simp [hr f] }⟩
    exact ⟨l.desc s, l.fac s, l.uniq s⟩

/-- Two moduli spaces of a stack are isomorphic compatibly with the maps to them. -/
theorem exists_iso {c c' : Cocone π} (h : IsModuliSpace c) (h' : IsModuliSpace c') :
    ∃ e : c.pt ≅ c'.pt, ∀ y, c.ι.app y ≫ e.hom = c'.ι.app y := by
  obtain ⟨a⟩ := h.nonempty_isColimit
  obtain ⟨b⟩ := h'.nonempty_isColimit
  exact ⟨a.coconePointUniqueUpToIso b, a.comp_coconePointUniqueUpToIso_hom b⟩

/-- A scheme is the moduli space of the stack that it represents. -/
theorem isModuliSpace_forget (X : Over B) : IsModuliSpace (Over.forgetCocone X) where
  nonempty_isColimit := ⟨
    { desc := fun s => s.ι.app (Over.mk (𝟙 X))
      fac := fun s y => s.w (Over.homMk y.hom : y ⟶ Over.mk (𝟙 X))
      uniq := fun s m h => (Category.id_comp m).symm.trans (h (Over.mk (𝟙 X))) }⟩
  exists_lift K _ _ b p := ⟨Over.mk p, Iso.refl _, Category.id_comp _⟩
  eq_iff K _ _ b x y _ _ :=
    let f (y : Over X) : y ⟶ Over.mk (𝟙 X) := Over.homMk y.hom
    have (y : Over X) := isStronglyCartesian_forget (f y)
    ⟨isSEquivalent_of_eq (f x.left) (f y.left), eq_of_isSEquivalent (Over.forgetCocone X)⟩

end General

section Scaled

open ScaledFunction

variable {k K ι : Type u} [Field k] [Field K]
  {b : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k)}

variable (b) in
/-- A tuple of elements of the field `K`, as an object over `K`. -/
abbrev tuple (c : ι → Γ(Spec (CommRingCat.of K), ⊤)) :
    CostructuredArrow (toBase (k := k) (ι := ι)) (Over.mk b) :=
  CostructuredArrow.mk (Y := fieldPoint b c) (𝟙 (Over.mk b))

instance (c : ι → Γ(Spec (CommRingCat.of K), ⊤)) : IsIso (tuple b c).hom :=
  inferInstanceAs (IsIso (𝟙 (Over.mk b)))

/-- The zero tuple is a degeneration of every tuple of elements of a field. -/
theorem isDegeneration_zero (c : ι → Γ(Spec (CommRingCat.of K), ⊤)) :
    IsDegeneration (tuple b c) (tuple b 0) := by
  let f : CostructuredArrow (toBase (k := k) (ι := ι)) (Over.mk b) :=
    CostructuredArrow.mk (Y := multiples b c)
      (Over.homMk (𝔸(PUnit; Spec (CommRingCat.of K)) ↘ Spec (CommRingCat.of K)) rfl)
  let u : CostructuredArrow (toBase (k := k) (ι := ι)) (Over.mk b) :=
    CostructuredArrow.mk (Y := unitMultiples b c) (unitMultiplesToPoint b c).map
  let i : u ⟶ f := CostructuredArrow.homMk (unitMultiplesι b c)
  let p : u ⟶ tuple b c := CostructuredArrow.homMk (unitMultiplesToPoint b c) (Category.comp_id _)
  let j : tuple b 0 ⟶ f := CostructuredArrow.homMk (zeroToMultiples b c)
    (Over.OverMorphism.ext (AffineSpace.homOfVector_over _ _))
  exact ⟨inferInstance, inferInstance, f, u, i, p, j, inferInstance, inferInstance, inferInstance,
    inferInstanceAs (IsIntegral 𝔸(PUnit; Spec (CommRingCat.of K))),
    inferInstanceAs (IsOpenImmersion (toBase.map (unitMultiplesι b c)).left),
    nonempty_unitMultiples b c⟩

/-- A component that vanishes for a tuple vanishes for its degenerations. -/
theorem eq_zero_of_isDegeneration {c d : ι → Γ(Spec (CommRingCat.of K), ⊤)}
    (h : IsDegeneration (tuple b c) (tuple b d)) {n : ι} (hc : c n = 0) : d n = 0 := by
  obtain ⟨-, -, f, u, i, g, j, -, -, -, hf, hi, hu⟩ := h
  have : IsIntegral f.left.base.left := hf
  have : IsOpenImmersion i.left.map.left := hi
  have : Nonempty u.left.base.left := hu
  have h₁ : u.left.val n = 0 := (Units.mul_right_eq_zero _).1
    ((g.left.pull_val n).symm.trans ((congrArg _ hc).trans (map_zero _)))
  have h₂ : i.left.map.left.appTop (f.left.val n) = 0 :=
    (i.left.pull_val n).trans (by rw [h₁, mul_zero])
  have h₃ : f.left.val n = 0 := by
    by_contra hn
    have hb : (f.left.base.left.basicOpen (f.left.val n) : Set f.left.base.left).Nonempty :=
      (TopologicalSpace.Opens.ne_bot_iff_nonempty _).1 (mt (basicOpen_eq_bot_iff _).1 hn)
    obtain ⟨_, hx, x, rfl⟩ := (i.left.map.left.isOpenEmbedding.isOpen_range.dense
      (Set.range_nonempty _)).inter_open_nonempty _ (f.left.base.left.basicOpen _).isOpen hb
    have hx' : x ∈ i.left.map.left ⁻¹ᵁ f.left.base.left.basicOpen (f.left.val n) := hx
    rw [Scheme.preimage_basicOpen_top, h₂, Scheme.basicOpen_zero] at hx'
    exact hx'
  exact (Units.mul_right_eq_zero _).1
    ((j.left.pull_val n).symm.trans ((congrArg _ h₃).trans (map_zero _)))

/-- The pairs `(1, 0)` and `(0, 1)` of elements of a field are S-equivalent, through `(0, 0)`, but
neither is a degeneration of the other. -/
theorem exists_isSEquivalent_not_isDegeneration :
    ∃ x y : CostructuredArrow (toBase (k := k) (ι := ULift Bool)) (Over.mk b),
      IsSEquivalent x y ∧ ¬ IsDegeneration x y ∧ ¬ IsDegeneration y x :=
  ⟨tuple b fun b => if b.down then 1 else 0, tuple b fun b => if b.down then 0 else 1,
    .trans _ _ _ (.rel _ _ (isDegeneration_zero _)) (.symm _ _ (.rel _ _ (isDegeneration_zero _))),
    fun h => one_ne_zero (eq_zero_of_isDegeneration h (n := ⟨false⟩) rfl),
    fun h => one_ne_zero (eq_zero_of_isDegeneration h (n := ⟨true⟩) rfl)⟩

/-- Every object over a field is isomorphic to a tuple of elements of the field. -/
theorem exists_iso_tuple (x : CostructuredArrow (toBase (k := k) (ι := ι)) (Over.mk b))
    [IsIso x.hom] : ∃ c, Nonempty (x ≅ tuple b c) :=
  let e := asIso x.hom
  ⟨fun i => pullFunction e.inv (x.left.val i), ⟨CostructuredArrow.isoMk
    (isoMk e fun i => (pullFunction_comp e.hom e.inv _).symm.trans
      ((congrArg (pullFunction · (x.left.val i)) e.hom_inv_id).trans (pullFunction_id _ _)))
      (Category.comp_id _)⟩⟩

/-- The elements `0` and `1` of a field are not isomorphic. -/
theorem isEmpty_iso_zero_one :
    IsEmpty (tuple b (0 : PUnit.{u + 1} → Γ(Spec (CommRingCat.of K), ⊤)) ≅ tuple b 1) :=
  ⟨fun e => (one_ne_zero : (1 : Γ(Spec (CommRingCat.of K), ⊤)) ≠ 0)
    ((map_one (pullFunction e.hom.left.map)).symm.trans
      ((e.hom.left.pull_val ⟨⟩).trans (mul_zero _)))⟩

/-- The point is the moduli space of the functions up to units: its only point in a field is the
class of `0` and `1`. -/
theorem isModuliSpace_toPoint (k : Type u) [Field k] : IsModuliSpace (toPoint k PUnit) where
  nonempty_isColimit := ⟨isColimitToPoint⟩
  exists_lift K _ _ b p := ⟨⟨Over.mk b, 0⟩, Iso.refl _, Over.OverMorphism.ext <|
    (Category.id_comp p.left).trans ((Category.comp_id p.left).symm.trans (Over.w p))⟩
  eq_iff K _ _ b x y _ _ := by
    refine ⟨fun _ => ?_, eq_of_isSEquivalent (toPoint k PUnit)⟩
    obtain ⟨c, ⟨e⟩⟩ := exists_iso_tuple x
    obtain ⟨d, ⟨e'⟩⟩ := exists_iso_tuple y
    have h (c : PUnit → Γ(Spec (CommRingCat.of K), ⊤)) :
        IsSEquivalent (tuple (k := k) b c) (tuple b 0) := .rel _ _ (isDegeneration_zero c)
    exact .trans _ _ _ (.trans _ _ _ (isSEquivalent_of_iso e) (h c))
      (.trans _ _ _ (.symm _ _ (h d)) (isSEquivalent_of_iso e'.symm))

/-- **The semistable points of the quotient of affine space by scaling:** the tuples of `n + 1`
functions without common zeros, read up to units, have projective `n`-space as moduli space. -/
theorem isModuliSpace_toProjectiveSpace (k : Type) [Field k] (n : ℕ) :
    IsModuliSpace (toProjectiveSpace k n) :=
  ScaledFunction.isModuliSpace_toProjectiveSpace

end Scaled

section Matrices

open MatrixFamily

variable {k K : Type u} [Field k] [Field K]
  {b : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k)}
  {n : ℕ} {A A' : Matrix (Fin n) (Fin n) Γ(Spec (CommRingCat.of K), ⊤)}

variable (b A) in
/-- A square matrix of elements of the field `K`, that is a module of length `n` over the polynomial
ring, as an object over `K`. -/
abbrev matrix : CostructuredArrow (toBase (k := k) (n := n)) (Over.mk b) :=
  CostructuredArrow.mk (Y := fieldPoint b A) (𝟙 (Over.mk b))

instance : IsIso (matrix b A).hom :=
  inferInstanceAs (IsIso (𝟙 (Over.mk b)))

/-- **A module with a filtration degenerates to the associated graded module:** a block triangular
matrix degenerates to its block diagonal part. -/
theorem isDegeneration_blockDiagonalPart {d : Fin n → ℕ} (hA : A.BlockTriangular d) :
    IsDegeneration (matrix b A) (matrix b (blockDiagonalPart A d)) := by
  let f : CostructuredArrow (toBase (k := k) (n := n)) (Over.mk b) :=
    CostructuredArrow.mk (Y := rees b A d)
      (Over.homMk (𝔸(PUnit; Spec (CommRingCat.of K)) ↘ Spec (CommRingCat.of K)) rfl)
  let u : CostructuredArrow (toBase (k := k) (n := n)) (Over.mk b) :=
    CostructuredArrow.mk (Y := unitRees b A d) (unitReesToPoint b hA).map
  let i : u ⟶ f := CostructuredArrow.homMk (unitReesι b A d)
  let p : u ⟶ matrix b A := CostructuredArrow.homMk (unitReesToPoint b hA) (Category.comp_id _)
  let j : matrix b (blockDiagonalPart A d) ⟶ f := CostructuredArrow.homMk (blockDiagonalToRees b hA)
    (Over.OverMorphism.ext (AffineSpace.homOfVector_over _ _))
  exact ⟨inferInstance, inferInstance, f, u, i, p, j, inferInstance, inferInstance, inferInstance,
    inferInstanceAs (IsIntegral 𝔸(PUnit; Spec (CommRingCat.of K))),
    inferInstanceAs (IsOpenImmersion (𝔸(PUnit; Spec (CommRingCat.of K)).basicOpen _).ι),
    ScaledFunction.nonempty_unitMultiples b fun _ : PUnit => 0⟩

/-- S-equivalent matrices have the same characteristic polynomial. -/
theorem charpoly_eq_of_isSEquivalent (h : IsSEquivalent (matrix b A) (matrix b A')) :
    A.charpoly = A'.charpoly := by
  ext i
  have h' := (cancel_epi (inv (𝟙 (Over.mk b)))).1
    (eq_of_isSEquivalent (x := matrix b A) (y := matrix b A') (charpolyCoeff k n i) h)
  have e (M : Matrix (Fin n) (Fin n) Γ(Spec (CommRingCat.of K), ⊤)) :=
    AffineSpace.homOfVector_appTop_coord b (fun _ : PUnit => M.charpoly.coeff i) ⟨⟩
  exact (e A).symm.trans
    ((congrArg (fun f => f.left.appTop (AffineSpace.coord _ PUnit.unit)) h').trans (e A'))

/-- **Two triangular matrices are S-equivalent if and only if the modules have the same composition
factors**, that is if they have the same diagonal entries up to order. -/
theorem isSEquivalent_iff_of_blockTriangular (hA : A.BlockTriangular id)
    (hA' : A'.BlockTriangular id) : IsSEquivalent (matrix b A) (matrix b A') ↔
      ∃ σ : Equiv.Perm (Fin n), A.diag ∘ σ = A'.diag := by
  have h {M : Matrix (Fin n) (Fin n) Γ(Spec (CommRingCat.of K), ⊤)} (hM : M.BlockTriangular id) :
      IsSEquivalent (matrix b M) (matrix b (Matrix.diagonal M.diag)) := by
    have e : blockDiagonalPart M Fin.val = Matrix.diagonal M.diag := by
      ext i j
      obtain rfl | hij := eq_or_ne i j
      · exact (if_pos rfl).trans (Matrix.diagonal_apply_eq _ _).symm
      · exact (if_neg (Fin.val_injective.ne hij)).trans (Matrix.diagonal_apply_ne _ hij).symm
    exact .rel _ _ (e ▸ isDegeneration_blockDiagonalPart fun i j hij => hM hij)
  refine ⟨fun h' => exists_perm_of_prod_eq ?_, fun ⟨σ, hσ⟩ => ?_⟩
  · exact (Matrix.charpoly_of_isUpperTriangular _ hA).symm.trans
      ((charpoly_eq_of_isSEquivalent h').trans (Matrix.charpoly_of_isUpperTriangular _ hA'))
  · let f : matrix b (Matrix.diagonal A'.diag) ⟶ matrix b (Matrix.diagonal A.diag) :=
      hσ ▸ CostructuredArrow.homMk (diagonalCompHom b A.diag σ) (Category.comp_id _)
    exact .trans _ _ _ (h hA)
      (.trans _ _ _ (.rel _ _ (isDegeneration_of_hom f)) (.symm _ _ (h hA')))

end Matrices

/-- Maps that are not cartesian make no objects S-equivalent: for schemes with a truth value the map
`pointWithHom` joins two points that are not. -/
theorem not_isSEquivalent_pointWith (K : Type u) [Field K] :
    ¬ IsSEquivalent (pointWith K true) (pointWith K false) := by
  have key {x y : CostructuredArrow (forgetValue (Spec (CommRingCat.of K))) (Over.mk (𝟙 _))}
      (h : IsSEquivalent x y) : x.left.2 = y.left.2 := by
    induction h with
    | rel x y h =>
      obtain ⟨-, -, f, u, i, p, j, _, _, _, -⟩ := h
      exact (snd_eq_of_isStronglyCartesian p.left).symm.trans
        ((snd_eq_of_isStronglyCartesian i.left).trans (snd_eq_of_isStronglyCartesian j.left).symm)
    | refl x => rfl
    | symm x y _ h => exact h.symm
    | trans x y z _ _ h h' => exact h.trans h'
  exact fun h => Bool.false_ne_true (key h).symm

section Laws

variable (k : Type u) [Field k]

/-- The point is not the moduli space of the stack that the dual numbers represent. -/
theorem not_isModuliSpace_extend :
    ¬ IsModuliSpace ((Over.forgetCocone (dualNumbers k)).extend (dualNumbersToPoint k)) := by
  intro h
  obtain ⟨e, he⟩ := exists_iso (isModuliSpace_forget (dualNumbers k)) h
  have h₁ : e.hom = dualNumbersToPoint k := (Category.id_comp e.hom).symm.trans
    ((he (Over.mk (𝟙 (dualNumbers k)))).trans (Category.id_comp (dualNumbersToPoint k)))
  exact not_isIso_dualNumbersToPoint k (h₁ ▸ e.isIso_hom)

/-- The affine line is not the moduli space of itself as a single family: its rational points are
not objects. -/
theorem not_isModuliSpace_singleFamily [IsAlgClosed k] :
    ¬ IsModuliSpace (singleFamily (affineLine k)) := fun h =>
  have ⟨_, e, _⟩ := h.exists_lift k (𝟙 _) (affinePoint 0)
  (isEmpty_affineLine_iso (𝟙 _)).false e

end Laws

end StatementNotions.ModuliSpaceSanity

end
