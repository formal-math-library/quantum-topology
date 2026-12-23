import Canon.Lemmas.Links5.Connection.Compactness
import Canon.Lemmas.Links5.Connection.Fusion
import Canon.Lemmas.Published5.ConnectionSum
import Canon.Published5.FlatField
import Canon.Published5.OpenStrings.Sanity

/-!
# Tests for isomorphisms of bimodules from flat fields

* Values: open strings, and multiples of the identity matrices.
* Example: an isomorphism that exchanges the two summands of a connection.
* Every isomorphism comes from exactly one flat field.
* Unitary flat fields give unitary isomorphisms.
-/

namespace Published5.FlatFieldIsoSanity

open CategoryTheory OpenStringsSanity PathSystem VonNeumannAlgebra
open scoped Matrix

variable {K L : PointedGraph} {α β : Connection K L}

theorem toHom_openString (u : FlatField α β) {n v w} {ξ : K.Path n v} {m : α.Edge v w}
    {η : L.Path n w}
    {x : L.paths.intertwiners α.paths} (hx : IsOpenString (R := α.paths) x ⟨v, ξ, m⟩ η)
    {y : β.Edge v w → L.paths.intertwiners β.paths}
    (hy : ∀ m', IsOpenString (R := β.paths) (y m') ⟨v, ξ, m'⟩ η) :
    u.toHom.toCLM (vector x) = ∑ m', u.val v w m' m • vector (y m') := by
  have h1 := Links5.toCLM_ofLevel (R := α.paths) (R' := β.paths) (n := n) (T := u.toIntertwiner)
    (fun k _ => whisker_mul_exchange u.whisker_mul_matrix) (x.1 n)
  rw [Links5.ofLevel_eq_vector hx.startsAt] at h1
  refine h1.trans ?_
  simp only [(hy _).vector_eq, ← map_smul, ← map_sum]
  refine congrArg _ (funext fun w' => ?_)
  rw [hx.1, Finset.sum_apply]
  obtain rfl | hw := eq_or_ne w' w
  · simp only [Pi.smul_apply, Pi.single_eq_same]
    ext ⟨v', p, e⟩ q
    refine (whisker_mul_apply u.val w' _ v' p e q).trans ?_
    by_cases hp : (⟨v', p⟩ : (v : K.Vertex) × K.Path n v) = ⟨v, ξ⟩
    · cases hp
      simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
    · have h2 : ∀ {E : K.Vertex → Type} (a : E v) (b : E v'),
          (⟨v, ξ, a⟩ : (v : K.Vertex) × K.Path n v × E v) ≠ ⟨v', p, b⟩ := fun a b h =>
        hp (congrArg (fun q => (⟨q.1, q.2.1⟩ : (v : K.Vertex) × K.Path n v)) h.symm)
      exact (Finset.sum_eq_zero fun e' _ => mul_eq_zero_of_right _
        (Matrix.single_apply_of_row_ne (h2 (E := (α.Edge · w')) m e') _ _ _)).trans
          ((Matrix.sum_apply _ _ _ _).trans (Finset.sum_eq_zero fun e' _ => mul_eq_zero_of_right _
            (Matrix.single_apply_of_row_ne (h2 (E := (β.Edge · w')) e' e) _ _ _))).symm
  · simp only [Pi.smul_apply, Pi.single_eq_of_ne hw, Matrix.mul_zero, smul_zero,
      Finset.sum_const_zero]

/-- Value. The vertical edge `m` of an open string is replaced by the combination of vertical edges
that the first field gives. -/
theorem toIso_openString (u : FlatField α β) (u' : FlatField β α) (h h') {n v w} {ξ : K.Path n v}
    {m : α.Edge v w} {η : L.Path n w} {x : L.paths.intertwiners α.paths}
    (hx : IsOpenString (R := α.paths) x ⟨v, ξ, m⟩ η) {y : β.Edge v w → L.paths.intertwiners β.paths}
    (hy : ∀ m', IsOpenString (R := β.paths) (y m') ⟨v, ξ, m'⟩ η) :
    (u.toIso u' h h').hom.toCLM (vector x) = ∑ m', u.val v w m' m • vector (y m') :=
  toHom_openString u hx hy

/-- Value. The multiples `c • 1` of the identity matrices give the multiplication by `c`. -/
theorem toIso_of_val_eq_smul {u : FlatField α α} {c : ℂ} (hu : ∀ x z, u.val x z = c • 1)
    (u' h h') (v) :
    (u.toIso u' h h').hom.toCLM v = c • v := by
  have h1 : u.toIntertwiner = c • PathSystem.id α.paths := Subtype.ext <| funext fun n =>
    funext fun w => by
    refine (congrArg (whisker (K.Path n) · w) (funext fun x => funext (hu x))).trans ?_
    refine (Links5.whisker_smul c (fun x z => (1 : Matrix (α.Edge x z) (α.Edge x z) ℂ)) w).trans ?_
    rw [whisker_one]
    rfl
  refine (congrArg (fun T => toCLM T v) h1).trans ?_
  rw [map_smul, toCLM_id]
  rfl

/-- Example. If a connection is added to itself, the bimodule of the sum has an isomorphism that
exchanges the vertical edges of the two summands. -/
theorem exists_toIso_exchange (α : Connection K L) :
    ∃ (u : FlatField (α.sum α) (α.sum α)) (h h' : _),
    ∀ {n v w} {ξ : K.Path n v} {m : α.Edge v w} {η : L.Path n w}
      {x y : L.paths.intertwiners (α.sum α).paths},
        IsOpenString (R := (α.sum α).paths) x ⟨v, ξ, .inl m⟩ η →
          IsOpenString (R := (α.sum α).paths) y ⟨v, ξ, .inr m⟩ η →
            (u.toIso u h h').hom.toCLM (vector x) = vector y ∧
              (u.toIso u h h').hom.toCLM (vector y) = vector x := by
  let u : FlatField (α.sum α) (α.sum α) := ⟨fun x z => .fromBlocks 0 1 1 0, fun k m m' l => by
    rw [Connection.sum_edge_sum, Connection.sum_edge_sum]
    rcases m with m | m <;> rcases m' with m' | m' <;>
      simp [Connection.sum, Connection.sumVal, Matrix.one_apply]⟩
  have h x z : u.val x z * u.val x z = 1 := by
    refine (Matrix.fromBlocks_multiply _ _ _ _ _ _ _ _).trans ?_
    simp only [Matrix.mul_one, Matrix.mul_zero, zero_add, add_zero]
    exact Matrix.fromBlocks_one
  refine ⟨u, h, h, fun {n v w ξ m η x y} hx hy => ?_⟩
  choose t ht using fun m' => exists_openString (R := (α.sum α).paths)
    (⟨v, ξ, m'⟩ : (α.sum α).paths.path n w) η
  have h1 {m m'} {x y} (hx : IsOpenString (R := (α.sum α).paths) x ⟨v, ξ, m⟩ η)
      (hy : IsOpenString (R := (α.sum α).paths) y ⟨v, ξ, m'⟩ η) (hm : u.val v w m' m = 1)
      (hm' : ∀ n ≠ m', u.val v w n m = 0) : (u.toIso u h h).hom.toCLM (vector x) = vector y := by
    rw [toIso_openString u u h h hx ht,
      Finset.sum_eq_single_of_mem m' (Finset.mem_univ m') fun n _ hn => by rw [hm' n hn, zero_smul],
      hm, one_smul, hy.vector_eq, (ht m').vector_eq]
  refine ⟨h1 hx hy (Matrix.one_apply_eq m) ?_, h1 hy hx (Matrix.one_apply_eq m) ?_⟩
  · rintro (n | n) hn
    · rfl
    · exact Matrix.one_apply_ne fun h => hn (congrArg _ h)
  · rintro (n | n) hn
    · exact Matrix.one_apply_ne fun h => hn (congrArg _ h)
    · rfl

/-- Every isomorphism comes from exactly one flat field. -/
theorem existsUnique_toIso_eq (i : α.toBimodule ≅ β.toBimodule) :
    ∃! u : FlatField α β, ∃ u' h h', u.toIso u' h h' = i := by
  obtain ⟨u, hu⟩ := Links5.bijective_toHom.2 i.hom
  obtain ⟨v, hv⟩ := Links5.bijective_toHom.2 i.inv
  have h1 : Links5.compFlat u v = Links5.idFlat α := Links5.bijective_toHom.1 <| by
    rw [Links5.toHom_compFlat, Links5.toHom_idFlat, hu, hv, i.hom_inv_id]
  have h2 : Links5.compFlat v u = Links5.idFlat β := Links5.bijective_toHom.1 <| by
    rw [Links5.toHom_compFlat, Links5.toHom_idFlat, hu, hv, i.inv_hom_id]
  refine ⟨u, ⟨v, fun x z => congrFun (congrFun (congrArg FlatField.val h1) x) z,
    fun x z => congrFun (congrFun (congrArg FlatField.val h2) x) z, Iso.ext hu⟩, ?_⟩
  rintro w ⟨w', h, h', rfl⟩
  exact Links5.bijective_toHom.1 hu.symm

/-- If the first field is unitary, the second one is its adjoint, and the isomorphism is unitary. -/
theorem norm_toIso (u : FlatField α β) (u' h h') (hu : ∀ x z, (u.val x z)ᴴ * u.val x z = 1) :
    (∀ x z, u'.val x z = (u.val x z)ᴴ) ∧ ∀ v, ‖(u.toIso u' h h').hom.toCLM v‖ = ‖v‖ := by
  refine ⟨fun x z => ?_,
    (ContinuousLinearMap.norm_map_iff_adjoint_comp_self (toCLM u.toIntertwiner)).2 ?_⟩
  · rw [← Matrix.one_mul (u'.val x z), ← hu, Matrix.mul_assoc, h', Matrix.mul_one]
  rw [adjoint_toCLM_comp_toCLM]
  refine toCLM_eq_one (.of_forall fun n => funext fun w => ?_)
  refine (congrArg (· * _) (whisker_conjTranspose u.val w)).trans
    ((whisker_mul _ u.val w).symm.trans ?_)
  simp only [hu]
  exact whisker_one w

end Published5.FlatFieldIsoSanity
