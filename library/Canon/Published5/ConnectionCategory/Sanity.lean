import Canon.Lemmas.Links5.Connection.Relabel
import Canon.Published5.Connection.Sanity
import Canon.Published5.ConnectionCategory
import Canon.Published5.ConnectionCategory.Basic.Sanity

/-!
# Tests for the monoidal category of connections

* Example: the connections of unitary matrices. Their tensor products are matrix products, so the
  order of the factors matters.
* The functor to bimodules is monoidal, and its structure maps multiply open strings.
* The tensor products of morphisms, the associator and the unitors on products of open strings.
-/

namespace Published5.ConnectionTensorSanity

open CategoryTheory Connection ConnectionCategory MonoidalCategory PathSystem VonNeumannAlgebra

variable {K : PointedGraph} {α β γ : Connection K K}

/-- Value. The tensor product of the connections of two unitary matrices is the connection of their
product. -/
theorem nonempty_iso_tensorObj_unitaryConnection {m : ℕ} [NeZero m]
    (U V : Matrix.unitaryGroup (Fin m) ℂ) :
    Nonempty ((unitaryConnection U ⊗ unitaryConnection V : ConnectionCategory (parallelGraph m)) ≅
      unitaryConnection (U * V)) :=
  let ⟨_, h⟩ := ConnectionProdSanity.exists_unitaryConnection_prod U V
  ⟨Links5.relabelIso _ h⟩

/-- The tensor product is not commutative. -/
theorem exists_isEmpty_iso_tensorObj_comm :
    ∃ α β : ConnectionCategory (parallelGraph 2), IsEmpty (α ⊗ β ≅ β ⊗ α) := by
  obtain ⟨U, V, h⟩ := exists_unitary_not_commute
  refine ⟨unitaryConnection U, unitaryConnection V, ⟨fun i => ?_⟩⟩
  obtain ⟨j⟩ := nonempty_iso_tensorObj_unitaryConnection U V
  obtain ⟨k⟩ := nonempty_iso_tensorObj_unitaryConnection V U
  obtain ⟨c, hc⟩ := (ConnectionCategorySanity.nonempty_iso_unitaryConnection_iff (U * V) (V * U)).1
    ⟨j.symm ≪≫ i ≪≫ k⟩
  exact one_ne_zero (h c 1 (hc.symm.trans (one_smul ℂ _).symm)).2

/-- Value. The structure map of the functor to bimodules sends the tensor of two open strings to
their product. -/
theorem μ_tmul (x : K.paths.intertwiners α.paths) (y : K.paths.intertwiners β.paths) :
    (Functor.LaxMonoidal.μ (toSector K) α β).toCLM ((BimoduleBicategory.fusion
      (P := BimoduleBicategory.of K.standardForm) (Q := BimoduleBicategory.of K.standardForm)
        (R := BimoduleBicategory.of K.standardForm) α.toBimodule β.toBimodule).tmul (bounded x)
        (vector y)) =
      vector (comp (mulOpen β x) y) :=
  (prodIso_tmul x _).trans (toCLM_vector _ y)

/-- Value. The structure map of the units sends a string to the string as an open string. -/
theorem ε_vector (a : K.Strings) :
    (Functor.LaxMonoidal.ε (toSector K)).toCLM (vector a) = vector (comp (unitOpen K) a) :=
  toCLM_vector _ a

/-- The associator sends `(x · y) · z` to `x · (y · z)`. -/
theorem associator_mulOpen (x : K.paths.intertwiners α.paths) (y : K.paths.intertwiners β.paths)
    (z : K.paths.intertwiners γ.paths) :
    ((toSector K).map (associator (C := ConnectionCategory K) α β γ).hom).toCLM
      (vector (comp (mulOpen γ (comp (mulOpen β x) y)) z)) =
        vector (comp (mulOpen (β.prod γ) x) (comp (mulOpen γ y) z)) := by
  rw [Links5.associator_hom, ← toCLM_vector, ← toCLM_vector, ← toCLM_vector]
  exact (DFunLike.congr_fun (toCLM_comp _ _) (vector z)).symm.trans
    ((congrArg (toCLM · (vector z)) (Links5.mulOpen_mulOpen x y)).trans
      (DFunLike.congr_fun (toCLM_comp _ _) (vector z)))

/-- The left unitor sends `a · x`, for a string `a` as an open string of the trivial connection, to
the product of `a` and `x`. -/
theorem leftUnitor_mulOpen (a : K.Strings) (x : K.paths.intertwiners α.paths) :
    ((toSector K).map (leftUnitor (C := ConnectionCategory K) α).hom).toCLM
      (vector (comp (mulOpen α (comp (unitOpen K) a)) x)) = vector (comp (α.leftMul a) x) := by
  rw [Links5.leftUnitor_hom, ← toCLM_vector, ← toCLM_vector]
  exact (DFunLike.congr_fun (toCLM_comp _ _) (vector x)).symm.trans
    (congrArg (toCLM · (vector x)) (Links5.unitLeftFlat_mulOpen a))

/-- The right unitor sends `x · a`, for a string `a` as an open string of the trivial connection, to
the product of `x` and `a`. -/
theorem rightUnitor_mulOpen (x : K.paths.intertwiners α.paths) (a : K.Strings) :
    ((toSector K).map (rightUnitor (C := ConnectionCategory K) α).hom).toCLM
      (vector (comp (mulOpen (one K) x) (comp (unitOpen K) a))) = vector (comp x a) := by
  have h := congrArg (toCLM · (vector a)) (Links5.unitRightFlat_mulOpen x)
  rw [toCLM_comp, toCLM_comp] at h
  rw [Links5.rightUnitor_hom, ← toCLM_vector, ← toCLM_vector, ← toCLM_vector]
  exact h

/-- The tensor product of an identity and a morphism `f` sends `x · y` to `x · f y`. -/
theorem whiskerLeft_mulOpen {β γ : ConnectionCategory K} (f : β ⟶ γ)
    (x : K.paths.intertwiners α.paths)
    {y : K.paths.intertwiners (Connection.paths (K := K) β)}
    {z : K.paths.intertwiners (Connection.paths (K := K) γ)}
    (h : ((toSector K).map f).toCLM (vector y) = vector z) :
    ((toSector K).map (MonoidalCategory.whiskerLeft (C := ConnectionCategory K) α f)).toCLM
      (vector (comp (mulOpen (L := K) β x) y)) = vector (comp (mulOpen (L := K) γ x) z) := by
  obtain ⟨u, rfl⟩ := (Links5.bijective_ofFlat β γ).2 f
  rw [Links5.whiskerLeft_ofFlat, ← toCLM_vector, ← toCLM_vector, ← h]
  exact (DFunLike.congr_fun (toCLM_comp _ _) (vector y)).symm.trans
    ((congrArg (toCLM · (vector y)) (Links5.comp_mulOpen_toIntertwiner x u).symm).trans
      (DFunLike.congr_fun (toCLM_comp _ _) (vector y)))

theorem bounded_eq_bounded {x y : K.paths.intertwiners α.paths} (h : vector x = vector y) :
    bounded x = bounded y :=
  Subtype.ext <| ext_vector fun a => by
    have h1 := congrArg (α.right ⟨toCLM a, PointedGraph.toCLM_mem a⟩).unop h
    rwa [right_vector, right_vector, PointedGraph.toCLM_vacuum] at h1

/-- The tensor product of a morphism `f` and an identity sends `x · y` to `f x · y`. -/
theorem whiskerRight_mulOpen {α β : ConnectionCategory K} (f : α ⟶ β) (γ : Connection K K)
    {x : K.paths.intertwiners (Connection.paths (K := K) α)}
    {y : K.paths.intertwiners (Connection.paths (K := K) β)}
    (h : ((toSector K).map f).toCLM (vector x) = vector y) (z : K.paths.intertwiners γ.paths) :
    ((toSector K).map (MonoidalCategory.whiskerRight (C := ConnectionCategory K) f γ)).toCLM
      (vector (comp (mulOpen γ x) z)) = vector (comp (mulOpen γ y) z) := by
  obtain ⟨u, rfl⟩ := (Links5.bijective_ofFlat α β).2 f
  have h1 := bounded_eq_bounded ((toCLM_vector u.toIntertwiner x).symm.trans h)
  have h2 : toCLM (mulOpen γ (comp u.toIntertwiner x)) (vector z) = toCLM (mulOpen γ y)
    (vector z) :=
    (prodIso_tmul _ _).symm.trans ((congrArg (fun b => (prodIso (K := K) β γ).hom.toCLM
      ((BimoduleBicategory.fusion _ _).tmul b (vector z))) h1).trans (prodIso_tmul _ _))
  rw [Links5.mulOpen_comp, toCLM_comp] at h2
  rw [Links5.ofFlat_whiskerRight, ← toCLM_vector, ← toCLM_vector]
  exact h2

end Published5.ConnectionTensorSanity
