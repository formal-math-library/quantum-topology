/-
The cyclic state sum under renamings of a complex.
-/
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.Edges
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.Decoration
import Canon.RelativeModular.Spherical.StateSum.Proofs.Renaming

/-!
# The cyclic state sum under renamings

A renaming of a complex of tetrahedra carries charges and decorations to the renamed complex. With
the listings by corresponding ranks and with corresponding roots the cyclic state sums are equal.

## Main definitions

* `SpineCalculus.TetComplex.Renaming.charge`: the transported charges.
* `SpineCalculus.TetComplex.Renaming.decoration`: the transported decoration.

## Main results

* `SpineCalculus.TetComplex.Renaming.isChargeMod_charge`: transported charges are charges.
* `SpineCalculus.TetComplex.Renaming.cyclicSum_eq`, `decoratedSum_eq`: the sums are equal.
-/

noncomputable section

open Finset
open scoped Classical

namespace SpineCalculus.TetComplex.Renaming

variable {K K' : TetComplex} (R : Renaming K K')

/-- Values on the edges of the tetrahedra, carried along a renaming. -/
def charge {A : Type*} (c : K.Tet → Fin 4 → Fin 4 → A) : K'.Tet → Fin 4 → Fin 4 → A :=
  fun t a b => c (R.tet.symm t) ((R.relist (R.tet.symm t)).symm a)
    ((R.relist (R.tet.symm t)).symm b)

/-- The carried values at a corresponding pair. -/
theorem charge_relist {A : Type*} (c : K.Tet → Fin 4 → Fin 4 → A) (t : K.Tet) (a b : Fin 4) :
    R.charge c (R.tet t) (R.relist t a) (R.relist t b) = c t a b := by
  unfold charge
  rw [R.tet.symm_apply_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- Carried values have corresponding totals. -/
theorem edgeTotal_charge {A : Type*} [AddCommMonoid A] (c : K.Tet → Fin 4 → Fin 4 → A)
    (hc : ∀ t a b, a ≠ b → c t b a = c t a b) (e : K.Edge) :
    K'.edgeTotal (R.charge c) (R.edge e) = K.edgeTotal c e := by
  rw [edgeTotal, edgeTotal, sum_filter, sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type,
    ← Equiv.sum_comp R.tet]
  refine sum_congr rfl fun t _ => ?_
  have hs : ∀ a b, a ≠ b → R.charge c (R.tet t) b a = R.charge c (R.tet t) a b := by
    intro a b hab
    obtain ⟨a, rfl⟩ := (R.relist t).surjective a
    obtain ⟨b, rfl⟩ := (R.relist t).surjective b
    rw [R.charge_relist, R.charge_relist, hc t a b fun h => hab (congrArg _ h)]
  have h := sum_lt_perm (fun a b => if K.edge t a b = e then c t a b else 0)
    (fun a b hab => by rw [K.edge_symm, hc t a b hab]) 1
  have h' := sum_lt_perm
    (fun a b => if K'.edge (R.tet t) a b = R.edge e then R.charge c (R.tet t) a b else 0)
    (fun a b hab => by rw [K'.edge_symm, hs a b hab]) (R.relist t)
  rw [sum_filter] at h h'
  simp only [← ite_and] at h h'
  rw [h, h']
  simp only [charge_relist, Equiv.Perm.coe_one, id_eq,
    R.edge_eq t _ _ (by decide : (0 : Fin 4) ≠ 1),
    R.edge_eq t _ _ (by decide : (2 : Fin 4) ≠ 3),
    R.edge_eq t _ _ (by decide : (1 : Fin 4) ≠ 2),
    R.edge_eq t _ _ (by decide : (0 : Fin 4) ≠ 3),
    R.edge_eq t _ _ (by decide : (0 : Fin 4) ≠ 2),
    R.edge_eq t _ _ (by decide : (1 : Fin 4) ≠ 3), R.edge.apply_eq_iff_eq]
  congr

/-- Carried charges are charges. -/
theorem isChargeMod_charge {N : ℕ} {c : K.Tet → Fin 4 → Fin 4 → ZMod N}
    (hc : K.IsChargeMod N c) : K'.IsChargeMod N (R.charge c) := by
  refine ⟨fun t a b hab => hc.1 _ _ _ ((R.relist _).symm.injective.ne hab), fun t τ => ?_,
    fun e => ?_⟩
  · exact hc.2.1 (R.tet.symm t) (τ.trans (R.relist _).symm)
  · obtain ⟨e, rfl⟩ := R.edge.surjective e
    rw [R.edgeTotal_charge c hc.1, hc.2.2 e, if_congr (R.mem_link e) rfl rfl]

/-- The listings by corresponding ranks correspond. -/
theorem rankOrder_tet {rk : K.Vertex ↪ ℕ} {rk' : K'.Vertex ↪ ℕ}
    (hrk : ∀ v, rk' (R.vertex v) = rk v) (t : K.Tet) :
    K'.rankOrder rk' (R.tet t) = R.relist t * K.rankOrder rk t := by
  refine K'.rankOrder_eq rk' fun a b hab => ?_
  simpa [R.vertex_eq, hrk] using K.strictMono_rankOrder rk t hab

variable (N : ℕ) [NeZero N]

/-- A renaming keeps the cyclic state sum of the listings by rank. -/
theorem cyclicSum_eq {rk : K.Vertex ↪ ℕ} {rk' : K'.Vertex ↪ ℕ}
    (hrk : ∀ v, rk' (R.vertex v) = rk v) {r : K.Edge → ℂ} {r' : K'.Edge → ℂ}
    (hr : ∀ e, r' (R.edge e) = r e) {q : K.Tet → Fin 3 → ℂ} {q' : K'.Tet → Fin 3 → ℂ}
    (hq : ∀ t, q' (R.tet t) = q t) (c : K.Tet → Fin 4 → Fin 4 → ZMod N) :
    K'.cyclicSum N (K'.rankOrder rk') r' q' (R.charge c) =
      K.cyclicSum N (K.rankOrder rk) r q c := by
  have hw : ∀ (σ : K.Face → ZMod N) (t : K.Tet),
      K'.cyclicWeight N (K'.rankOrder rk') q' (R.charge c) (σ ∘ R.face.symm) (R.tet t) =
        K.cyclicWeight N (K.rankOrder rk) q c σ t := fun σ t => by
    have hf : ∀ p, R.face.symm (K'.listFace (K'.rankOrder rk') (R.tet t) p) =
        K.listFace (K.rankOrder rk) t p := fun p => by
      rw [listFace, R.rankOrder_tet hrk, Equiv.Perm.mul_apply, R.faceOf_eq,
        Equiv.symm_apply_apply, listFace]
    have hs : Equiv.Perm.sign (K'.rankOrder rk' (R.tet t)) =
        Equiv.Perm.sign (K.rankOrder rk t) := by
      rw [R.rankOrder_tet hrk, map_mul, R.sign_relist, one_mul]
    rw [cyclicWeight, cyclicWeight, hq]
    simp only [Function.comp_apply, hf, hs]
    simp only [R.rankOrder_tet hrk, Equiv.Perm.mul_apply, R.charge_relist]
  have hC : K'.cyclicContraction N (K'.rankOrder rk') q' (R.charge c) =
      K.cyclicContraction N (K.rankOrder rk) q c := by
    refine (Fintype.sum_equiv (R.face.arrowCongr (Equiv.refl (ZMod N))) _ _ fun σ => ?_).symm
    refine Fintype.prod_equiv R.tet _ _ fun t => ?_
    rw [← hw σ t]
    rfl
  have hP : ∏ e ∈ univ.filter (· ∉ K'.link), r' e ^ (2 * (N / 2)) =
      ∏ e ∈ univ.filter (· ∉ K.link), r e ^ (2 * (N / 2)) := by
    rw [prod_filter, prod_filter, ← Equiv.prod_comp R.edge]
    simp [hr, R.mem_link]
  rw [cyclicSum, cyclicSum, hC, hP, Fintype.card_congr R.vertex]

/-- The decoration carried along a renaming. -/
def decoration (D : K.Decoration) : K'.Decoration where
  value e v := D.value (R.edge.symm e) (R.vertex.symm v)
  value_inv e u v h := by
    obtain ⟨e, rfl⟩ := R.edge.surjective e
    obtain ⟨t, a, b, hab, rfl⟩ := K.exists_edge_eq e
    rw [← R.edge_eq t a b hab, K'.ends_edge _ _ _ ((R.relist t).injective.ne hab), R.vertex_eq,
      R.vertex_eq] at h
    rw [R.edge.symm_apply_apply]
    refine D.value_inv _ _ _ ?_
    rw [K.ends_edge t a b hab]
    have h' := congrArg (Sym2.map R.vertex.symm) h
    simpa using h'
  value_mul t a b c hab hbc hac := by
    obtain ⟨t, rfl⟩ := R.tet.surjective t
    obtain ⟨a, rfl⟩ := (R.relist t).surjective a
    obtain ⟨b, rfl⟩ := (R.relist t).surjective b
    obtain ⟨c, rfl⟩ := (R.relist t).surjective c
    rw [(R.relist t).injective.ne_iff] at hab hbc hac
    simp only [R.vertex_eq, R.edge_eq t _ _ hab, R.edge_eq t _ _ hbc, R.edge_eq t _ _ hac,
      Equiv.symm_apply_apply]
    exact D.value_mul t a b c hab hbc hac
  point v := D.point (R.vertex.symm v)

/-- Carried decorations have corresponding squared brackets. -/
theorem sqBracket_decoration (D : K.Decoration) (e : K.Edge) :
    (R.decoration D).sqBracket (R.edge e) = D.sqBracket e := by
  obtain ⟨t, a, b, hab, rfl⟩ := K.exists_edge_eq e
  have h : K'.ends (R.edge (K.edge t a b)) =
      s(R.vertex (K.vertex t a), R.vertex (K.vertex t b)) := by
    rw [← R.edge_eq t a b hab, K'.ends_edge _ _ _ ((R.relist t).injective.ne hab), R.vertex_eq,
      R.vertex_eq]
  rw [(R.decoration D).sqBracket_eq h, D.sqBracket_eq (K.ends_edge t a b hab)]
  simp [decoration]

/-- A renaming keeps the sum of a decoration with the listings by rank. -/
theorem decoratedSum_eq {rk : K.Vertex ↪ ℕ} {rk' : K'.Vertex ↪ ℕ}
    (hrk : ∀ v, rk' (R.vertex v) = rk v) (D : K.Decoration)
    (c : K.Tet → Fin 4 → Fin 4 → ZMod N) :
    (R.decoration D).decoratedSum N (K'.rankOrder rk') (R.charge c) =
      D.decoratedSum N (K.rankOrder rk) c :=
  have hr : ∀ e, (R.decoration D).edgeRoot N (R.edge e) = D.edgeRoot N e := fun e => by
    rw [Decoration.edgeRoot, Decoration.edgeRoot, R.sqBracket_decoration]
  R.cyclicSum_eq N hrk hr (fun t => by
    have hedge : ∀ p q, p ≠ q →
        (R.decoration D).edgeRoot N (K'.listEdge (K'.rankOrder rk') (R.tet t) p q) =
          D.edgeRoot N (K.listEdge (K.rankOrder rk) t p q) := fun p q hpq => by
      rw [listEdge, R.rankOrder_tet hrk, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        R.edge_eq t _ _ ((K.rankOrder rk t).injective.ne hpq), hr, listEdge]
    simp (disch := decide) only [tetRoots, hedge]) c

/-- Vectors at the vertices carried along a renaming lift the decorations with corresponding
squared brackets, with equal state sums for the listings by rank. -/
theorem liftedSum_eq {rk : K.Vertex ↪ ℕ} {rk' : K'.Vertex ↪ ℕ}
    (hrk : ∀ v, rk' (R.vertex v) = rk v) {D : K.Decoration} {D' : K'.Decoration}
    (h : ∀ e, D'.sqBracket (R.edge e) = D.sqBracket e) {V : K.Vertex → Fin 2 → ℂ}
    (hV : D.IsLift V) (c : K.Tet → Fin 4 → Fin 4 → ZMod N) :
    D'.IsLift (V ∘ R.vertex.symm) ∧
      D'.liftedSum N (K'.rankOrder rk') (V ∘ R.vertex.symm) (R.charge c) =
        D.liftedSum N (K.rankOrder rk) V c := by
  refine ⟨fun t a b hab => ?_, R.cyclicSum_eq N hrk
    (fun e => by rw [Decoration.edgeRoot, Decoration.edgeRoot, h]) (fun t => ?_) c⟩
  · obtain ⟨t, rfl⟩ := R.tet.surjective t
    obtain ⟨a, rfl⟩ := (R.relist t).surjective a
    obtain ⟨b, rfl⟩ := (R.relist t).surjective b
    rw [(R.relist t).injective.ne_iff] at hab
    simp only [Function.comp_apply, R.vertex_eq, Equiv.symm_apply_apply, R.edge_eq t a b hab, h]
    exact hV t a b hab
  · simp [Decoration.liftRoots, R.rankOrder_tet hrk, R.vertex_eq]

end SpineCalculus.TetComplex.Renaming

end
