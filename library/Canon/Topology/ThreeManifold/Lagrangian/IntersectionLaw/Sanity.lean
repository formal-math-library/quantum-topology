import Canon.Topology.ThreeManifold.Lagrangian.IntersectionLaw
import Canon.Lemmas.SingularHomology.SphereHomology
import Canon.Models.FirstHomology

/-!
# Tests for the first real homology `realH1` and the maps induced on it

The values of `realH1` on spheres, the disc, the circle, the torus and a disjoint union; the maps
`realH1Map` of constant maps, homotopic maps, retracts, the power maps of the circle and the
inclusion of the boundary torus in the solid torus; the maps `realH1MapHomeomorph` of inverse
homeomorphisms, of homeomorphisms homotopic to the identity, of the exchange of the two factors of
the torus, of the inversion of the circle and of the linear homeomorphisms of the torus.
-/

namespace RealH1Sanity

open FirstHomology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-! ### The space `realH1` -/

/-- The first real homology of the `2`-sphere is zero. -/
theorem subsingleton_realH1_sphere_two :
    Subsingleton (realH1 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :=
  AlgebraicTopology.subsingleton_singularHomology_sphere (k := 1) (d := 2) one_ne_zero (by decide)

/-- The first real homology of the circle, as the unit sphere of the plane, is a line. -/
theorem nonempty_realH1_sphere_one_linearEquiv :
    Nonempty (realH1 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ≃ₗ[ℝ] ℝ) :=
  AlgebraicTopology.nonempty_singularHomology_sphere_linearEquiv (ModuleCat.of ℝ ℝ) (d := 1)
    one_ne_zero

/-- The first real homology of the circle group has dimension `1`. -/
theorem finrank_realH1_circle : Module.finrank ℝ (realH1 Circle) = 1 := by
  rw [(circleEquiv ℝ).finrank_eq, Module.finrank_self]

/-- The first real homology of the torus has dimension `2`. -/
theorem finrank_realH1_torus : Module.finrank ℝ (realH1 (Circle × Circle)) = 2 := by
  rw [Module.finrank_eq_card_basis (torusBasis ℝ), Fintype.card_fin]

/-- The first real homology of a contractible space is zero. -/
theorem subsingleton_realH1_of_contractible [ContractibleSpace X] : Subsingleton (realH1 X) :=
  H1_subsingleton ℝ

/-- The first real homology of the closed unit disc is zero. -/
theorem subsingleton_realH1_disc : Subsingleton (realH1 (Metric.closedBall (0 : ℂ) 1)) :=
  H1_disc ℝ

/-- The first real homology of a disjoint union is the product of those of the two pieces. -/
theorem nonempty_realH1_sum_linearEquiv (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] :
    Nonempty ((realH1 X × realH1 Y) ≃ₗ[ℝ] realH1 (X ⊕ Y)) :=
  ⟨sumEquiv ℝ X Y⟩

/-! ### The induced map `realH1Map` -/

/-- A constant map induces the zero map. -/
theorem realH1Map_const (y : Y) : realH1Map (ContinuousMap.const X y) = 0 :=
  H1map_const ℝ y

/-- Homotopic maps induce the same map. -/
theorem realH1Map_eq_of_homotopic {f g : C(X, Y)} (h : f.Homotopic g) :
    realH1Map f = realH1Map g :=
  H1map_eq_of_homotopic ℝ h

/-- A map of a space to itself that is homotopic to the identity induces the identity. -/
theorem realH1Map_eq_id_of_homotopic {f : C(X, X)} (h : f.Homotopic (ContinuousMap.id X)) :
    realH1Map f = LinearMap.id := by
  rw [← realH1Map_id]
  exact H1map_eq_of_homotopic ℝ h

/-- A map with a continuous left inverse induces an injective map. -/
theorem realH1Map_injective_of_comp_eq_id {f : C(X, Y)} {g : C(Y, X)}
    (h : g.comp f = ContinuousMap.id X) : Function.Injective (realH1Map f) := by
  have h' : realH1Map g ∘ₗ realH1Map f = LinearMap.id := by
    rw [← realH1Map_comp, h, realH1Map_id]
  exact Function.LeftInverse.injective (g := realH1Map g) fun a => LinearMap.congr_fun h' a

/-- The class of a loop is sent to the class of the image loop. -/
theorem realH1Map_cls (f : C(X, Y)) {x : X} (γ : Path x x) :
    realH1Map f (cls ℝ γ) = cls ℝ (γ.map f.continuous) :=
  H1map_cls ℝ f γ

/-- The `n`-th power map of the circle induces multiplication by `n`. -/
theorem realH1Map_powMap (n : ℤ) (a : realH1 Circle) : realH1Map (powMap n) a = n • a :=
  H1map_powMap ℝ n a

/-- The Dehn twist `(z, w) ↦ (z w, w)` of the torus fixes the class of the first circle and sends
the class of the second circle to the sum of the two. -/
theorem realH1Map_dehnT :
    realH1Map dehnT (cls ℝ muLoop) = cls ℝ muLoop ∧
      realH1Map dehnT (cls ℝ lamLoop) = cls ℝ muLoop + cls ℝ lamLoop :=
  ⟨dehnT_mu ℝ, dehnT_lam ℝ⟩

/-- The kernel of the map induced by the inclusion of the boundary torus in the solid torus
`D² × S¹` is the line spanned by the class of the meridian. -/
theorem ker_realH1Map_bdryIncl :
    LinearMap.ker (realH1Map bdryIncl) = Submodule.span ℝ {cls ℝ muLoop} :=
  ker_bdryIncl ℝ

/-! ### The map `realH1MapHomeomorph` of a homeomorphism -/

/-- The map of the inverse homeomorphism undoes the map of a homeomorphism. -/
theorem realH1MapHomeomorph_symm_apply_apply (e : X ≃ₜ Y) (a : realH1 X) :
    realH1MapHomeomorph e.symm (realH1MapHomeomorph e a) = a := by
  have h := realH1MapHomeomorph_trans e e.symm
  rw [Homeomorph.self_trans_symm, realH1MapHomeomorph_refl] at h
  exact (LinearMap.congr_fun h a).symm

/-- The map of a homeomorphism is bijective. -/
theorem realH1MapHomeomorph_bijective (e : X ≃ₜ Y) :
    Function.Bijective (realH1MapHomeomorph e) :=
  Function.bijective_iff_has_inverse.2 ⟨realH1MapHomeomorph e.symm,
    realH1MapHomeomorph_symm_apply_apply e, fun b => by
      simpa using realH1MapHomeomorph_symm_apply_apply e.symm b⟩

/-- A homeomorphism of a space that is homotopic to the identity induces the identity. -/
theorem realH1MapHomeomorph_eq_id_of_homotopic (e : X ≃ₜ X)
    (h : (⟨e, e.continuous⟩ : C(X, X)).Homotopic (ContinuousMap.id X)) :
    realH1MapHomeomorph e = LinearMap.id := by
  rw [← realH1Map_id]
  exact H1map_eq_of_homotopic ℝ h

/-- The exchange of the two factors of the torus exchanges the classes of the two circles. -/
theorem realH1MapHomeomorph_prodComm :
    realH1MapHomeomorph (Homeomorph.prodComm Circle Circle) (cls ℝ muLoop) = cls ℝ lamLoop ∧
      realH1MapHomeomorph (Homeomorph.prodComm Circle Circle) (cls ℝ lamLoop) = cls ℝ muLoop :=
  ⟨swap_mu ℝ, swap_lam ℝ⟩

/-- The inversion of the circle induces multiplication by `-1`. -/
theorem realH1MapHomeomorph_inv (a : realH1 Circle) :
    realH1MapHomeomorph (Homeomorph.inv Circle) a = -a := by
  have h : (⟨Homeomorph.inv Circle, (Homeomorph.inv Circle).continuous⟩ : C(Circle, Circle)) =
      powMap (-1) := ContinuousMap.ext fun z => (zpow_neg_one z).symm
  change realH1Map _ a = -a
  rw [h, realH1Map_powMap, neg_one_zsmul]

/-- The homeomorphism of the torus given by an integral matrix of determinant `1` preserves the
intersection form of the torus. -/
theorem torusForm_realH1MapHomeomorph_torusHomeo (A : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (x y : realH1 (Circle × Circle)) :
    torusForm ℝ (realH1MapHomeomorph (torusHomeo A) x) (realH1MapHomeomorph (torusHomeo A) y) =
      torusForm ℝ x y :=
  torusForm_torusHomeo ℝ A x y

end RealH1Sanity
