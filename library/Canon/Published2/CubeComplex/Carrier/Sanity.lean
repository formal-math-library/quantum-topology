import Canon.Lemmas.Topology.CubeComplex.StandardCube
import Canon.Published2.CubeComplex.Carrier

/-!
# Tests for centres of cubes and carriers of points

* A cube is the carrier of a point exactly when the point lies in its open cube.  The carrier of the
  centre of a cube is the cube, so different cubes have different centres.
* The centre does not depend on the coordinates of the cube.
* Values in the standard cube.
-/

noncomputable section

universe u

namespace Published2.CubeComplex.CarrierSanity

open _root_.CubeComplex

variable {X : Type u} [TopologicalSpace X] (K : CubeComplex X) {n : ℕ}

/-- A cube is the carrier of a point exactly when the point lies in its open cube. -/
theorem carrier_eq_iff (e : K.cell n) (x : X) :
    carrier K x = ⟨n, e⟩ ↔ ∃ y, IsInterior y ∧ K.map e y = x := by
  have h := (K.existsUnique_interior x).choose_spec
  constructor
  · intro he
    have h' : ∀ p : Σ n, K.cell n × Cube n, (IsInterior p.2.2 ∧ K.map p.2.1 p.2.2 = x) →
        (⟨p.1, p.2.1⟩ : Σ n, K.cell n) = ⟨n, e⟩ → ∃ y, IsInterior y ∧ K.map e y = x := by
      rintro ⟨m, e', y⟩ hy he'
      cases he'
      exact ⟨y, hy⟩
    exact h' _ h.1 he
  · rintro ⟨y, hy⟩
    exact congrArg (fun p : Σ n, K.cell n × Cube n => (⟨p.1, p.2.1⟩ : Σ n, K.cell n))
      (h.2 ⟨n, e, y⟩ hy).symm

/-- The carrier of the centre of a cube is the cube. -/
theorem carrier_centre (e : K.cell n) : carrier K (centre K e) = ⟨n, e⟩ :=
  (carrier_eq_iff K e _).2 ⟨_, fun _ => by norm_num, rfl⟩

/-- Different cubes have different centres. -/
theorem centre_injective : Function.Injective (centre K (n := n)) := fun e e' h => by
  simpa using (carrier_centre K e).symm.trans ((congrArg (carrier K) h).trans (carrier_centre K e'))

/-- The centre is fixed by the isometries of the cube, so it does not depend on the coordinates. -/
theorem map_apply_centre (e : K.cell n) (s : CubeIsometry n) :
    K.map e (s.apply fun _ => ⟨1 / 2, by norm_num, by norm_num⟩) = centre K e := by
  refine congrArg (K.map e) (funext fun i => ?_)
  unfold CubeIsometry.apply
  split_ifs
  · exact Subtype.ext (by norm_num [unitInterval.coe_symm_eq])
  · rfl

/-- The centre of the lower side of the square `[0, 1]²` is the point `(1/2, 0)`. -/
theorem centre_side : centre (StandardCube.complex 2)
      ⟨StandardCube.single 0, fun _ => false, fun _ => rfl⟩ =
    ![⟨1 / 2, by norm_num, by norm_num⟩, 0] := by
  let e : StandardCube.Face 2 1 := ⟨StandardCube.single 0, fun _ => false, fun _ => rfl⟩
  let c : Cube 1 := fun _ => ⟨1 / 2, by norm_num, by norm_num⟩
  have h (i) : e.free i ≠ 1 := (StandardCube.single_apply 0 i).trans_ne zero_ne_one
  exact funext (Fin.forall_fin_two.2 ⟨e.point_free c 0, e.point_fixed c h⟩)

/-- The carrier of a corner of the square is a vertex. -/
theorem carrier_corner : (carrier (StandardCube.complex 2) fun _ => 0).1 = 0 := by
  let v : StandardCube.Face 2 0 := ⟨OrderEmbedding.ofIsEmpty, fun _ => false, fun i => i.elim0⟩
  have h : v.point 0 = fun _ => 0 := funext fun j => v.point_fixed 0 fun i => i.elim0
  exact congrArg Sigma.fst ((carrier_eq_iff (StandardCube.complex 2) v _).2
    ⟨0, fun i => i.elim0, h⟩)

end Published2.CubeComplex.CarrierSanity

end
