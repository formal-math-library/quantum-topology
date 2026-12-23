import Canon.Lemmas.Links2.LocalCoefficients.UniversalCover
import Canon.Published2.LocalCoefficients.LocalSystem.Sanity
import Canon.Published2.LocalCoefficients.Monodromy

/-!
# Tests for the monodromy of a system of local coefficients

* Values: the loops that run one after the other act one after the other; the monodromy of a
  constant system is trivial; on the circle there are systems of rank one in which the loop that
  runs `k` times around acts by the `k`-th power of a given unit.
* The monodromies at two points correspond to each other under the transport along any path.
* On a path-connected space two systems are isomorphic exactly when their monodromy
  representations are, and every representation of the fundamental group is the monodromy of a
  system.
-/

namespace Published2.LocalCoefficients.Monodromy.Tests

open CategoryTheory

universe u v w

variable {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X]

/-- A loop `p` followed by a loop `q` acts by `p` first and by `q` afterwards. -/
theorem monodromy_trans (L : LocalSystem.{u, v, w} R X) {x : X} (p q : Path x x) (a : L.obj ⟨x⟩) :
    monodromy L x (FundamentalGroup.fromPath (.mk (p.trans q))) a =
      monodromy L x (FundamentalGroup.fromPath (.mk q))
        (monodromy L x (FundamentalGroup.fromPath (.mk p)) a) :=
  ConcreteCategory.congr_hom (L.map_comp (FundamentalGroupoid.fromPath (.mk p))
    (FundamentalGroupoid.fromPath (.mk q))) a

/-- The monodromy of a constant system is trivial. -/
theorem monodromy_constant (A : ModuleCat.{w} R) (x : X) :
    monodromy (constant X A : LocalSystem.{u, v, w} R X) x = 1 :=
  rfl

/-- For every unit `u` there is a system of rank one on the circle in which the loop that runs `k`
times around the circle acts by the multiplication by `u ^ k`. -/
theorem exists_circle (u : Rˣ) : ∃ χ : FundamentalGroupoid Circle ⥤ SingleObj Rˣ,
    ∀ (k : ℤ) (a : R), (monodromy (ofUnits χ) (Circle.exp 0)
      (FundamentalGroup.fromPath (.mk (Circle.loop 0 k))) a : R) = Units.val (u ^ k) * a := by
  obtain ⟨χ, hχ⟩ := LocalCoefficients.Tests.exists_circle u
  exact ⟨χ, fun k a => congrArg (fun v : Rˣ => (v : R) * a) (hχ k)⟩

/-- The transport along a path from `x` to `y` carries the monodromy at `x` to that at `y`. -/
theorem map_monodromy (L : LocalSystem.{u, v, w} R X) {x y : X} (q : Path x y)
    (γ : FundamentalGroup X x) (a : L.obj ⟨x⟩) :
    L.map (FundamentalGroupoid.fromPath (.mk q)) (monodromy L x γ a) =
      monodromy L y (FundamentalGroup.fundamentalGroupMulEquivOfPath q γ)
        (L.map (FundamentalGroupoid.fromPath (.mk q)) a) := by
  let r : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y := FundamentalGroupoid.fromPath (.mk q)
  have h : r ≫ FundamentalGroup.fundamentalGroupMulEquivOfPath q γ = γ ≫ r := by
    change r ≫ Groupoid.inv r ≫ γ ≫ r = γ ≫ r
    rw [← Category.assoc, Groupoid.comp_inv, Category.id_comp]
  have h' := ConcreteCategory.congr_hom (congrArg L.map h) a
  rw [L.map_comp, L.map_comp] at h'
  exact h'.symm

/-- On a path-connected space two systems of local coefficients are isomorphic exactly when their
monodromy representations at a point are. -/
theorem nonempty_iso_iff [PathConnectedSpace X] (L M : LocalSystem.{u, v, w} R X) (x : X) :
    Nonempty (L ≅ M) ↔ ∃ e : L.obj ⟨x⟩ ≃ₗ[R] M.obj ⟨x⟩,
      ∀ γ a, e (monodromy L x γ a) = monodromy M x γ (e a) := by
  refine ⟨fun ⟨α⟩ => ⟨(α.app ⟨x⟩).toLinearEquiv, fun γ a =>
    ConcreteCategory.congr_hom (α.hom.naturality γ) a⟩, fun ⟨e, he⟩ => ⟨?_⟩⟩
  let p (y : FundamentalGroupoid X) : FundamentalGroupoid.mk x ⟶ y :=
    FundamentalGroupoid.fromPath (.mk (PathConnectedSpace.somePath x y.as))
  let i : L.obj ⟨x⟩ ≅ M.obj ⟨x⟩ := e.toModuleIso
  have hi (δ : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk x) :
      L.map δ ≫ i.hom = i.hom ≫ M.map δ := ModuleCat.hom_ext (LinearMap.ext (he δ))
  refine NatIso.ofComponents (fun y => (asIso (L.map (p y))).symm ≪≫ i ≪≫ asIso (M.map (p y)))
    fun {y z} γ => ?_
  have h := hi (p y ≫ γ ≫ inv (p z))
  rw [← cancel_epi (L.map (p y))]
  simp only [Functor.map_comp, Functor.map_inv, Category.assoc] at h
  simp only [Iso.trans_hom, Iso.symm_hom, asIso_inv, asIso_hom, Category.assoc,
    IsIso.hom_inv_id_assoc]
  rw [reassoc_of% h, IsIso.inv_hom_id, Category.comp_id]

/-- On a path-connected space every representation of the fundamental group is the monodromy of a
system of local coefficients. -/
theorem exists_monodromy_eq [PathConnectedSpace X] (x : X) (V : Type w) [AddCommGroup V]
    [Module R V] (ρ : Representation R (FundamentalGroup X x) V) :
    ∃ (L : LocalSystem.{u, v, w} R X) (e : L.obj ⟨x⟩ ≃ₗ[R] V),
      ∀ γ a, e (monodromy L x γ a) = ρ γ (e a) := by
  let p (y : FundamentalGroupoid X) : FundamentalGroupoid.mk x ⟶ y :=
    FundamentalGroupoid.fromPath (.mk (PathConnectedSpace.somePath x y.as))
  let q {y z : FundamentalGroupoid X} (γ : y ⟶ z) : FundamentalGroup X x := p y ≫ γ ≫ inv (p z)
  have hq {y z t : FundamentalGroupoid X} (γ : y ⟶ z) (δ : z ⟶ t) : q (γ ≫ δ) = q δ * q γ := by
    rw [End.mul_def]
    simp [q]
  have hq' (y : FundamentalGroupoid X) : q (𝟙 y) = 1 := by
    rw [End.one_def]
    simp [q]
  let r : FundamentalGroup X x := p ⟨x⟩
  have hr (γ : FundamentalGroup X x) : r * q γ = γ * r := by
    rw [End.mul_def, End.mul_def]
    change (r ≫ γ ≫ inv r) ≫ r = r ≫ γ
    simp
  refine ⟨{ obj := fun _ => ModuleCat.of R V
            map := fun γ => ModuleCat.ofHom (ρ (q γ))
            map_id := fun y => by rw [hq', map_one]; rfl
            map_comp := fun γ δ => by rw [hq, map_mul]; rfl },
    LinearEquiv.ofLinearMap (ρ r) (ρ r⁻¹) ?_ ?_, fun γ a => ?_⟩
  · exact (map_mul ρ r r⁻¹).symm.trans ((congrArg ρ (mul_inv_cancel r)).trans (map_one ρ))
  · exact (map_mul ρ r⁻¹ r).symm.trans ((congrArg ρ (inv_mul_cancel r)).trans (map_one ρ))
  · have h := congrArg ρ (hr γ)
    rw [map_mul, map_mul] at h
    exact LinearMap.congr_fun h a

/-- The representation on the fibre which compares the chains with local coefficients to those of
the universal cover is the monodromy. -/
theorem fibreRep_eq {R : Type u} [CommRing R] (L : LocalSystem.{u, u, u} R X) (x : X) :
    fibreRep L x = Rep.of (monodromy L x) :=
  rfl

end Published2.LocalCoefficients.Monodromy.Tests
