import Canon.Other.Proofs.Lemmas.StableHomotopy.CompactifiedVectors
import Canon.Other.Proofs.Lemmas.StableHomotopy.SphereBase
import Canon.Other.Proofs.Lemmas.StableHomotopy.ThomBaseConnectivity
import Canon.Other.Proofs.StableHomotopy.HomotopyGroup

/-!
# The lowest stable homotopy of the source of a family of spheres

A level of the source of the universal family of spheres is its base times a sphere, with the base
times the point at infinity collapsed. So the source has no stable homotopy below one less than the
number of coordinates, and in that degree a class lies over one point of the base: as the base is
path connected in enough coordinates, the symmetries fix it.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open scoped unitInterval Topology
open Topology.Homotopy OnePoint CategoryTheory Spectrum LinkHomology

variable {ι : Type} [Fintype ι] [DecidableEq ι] {q : ℕ}

/-- The collapsed cube as the compactified coordinates. -/
abbrev coordinateSphere (ι : Type) [Fintype ι] (q : ℕ) :
    SphereWedge (Fintype.card (ι ⊕ Fin q)) Unit ≃ₜ OnePoint (Ambient ι q) :=
  compactifiedVectors (ι ⊕ Fin q)

theorem coordinateSphere_base (ι : Type) [Fintype ι] (q : ℕ) :
    coordinateSphere ι q SphereWedge.base = ∞ := rfl

namespace ThomDatum.SphereFibration

variable {D : ThomDatum ι} (S : D.SphereFibration)

/-- The class of a point of the base and a point of the collapsed cube. -/
def collapseClass (a : Quotient (S.orbitSetoid q) × SphereWedge (Fintype.card (ι ⊕ Fin q)) Unit) :
    Quotient (S.sphereSetoid q) :=
  Quotient.liftOn a.1 (fun b => Quotient.mk _ (b.1, b.2, coordinateSphere ι q a.2))
    fun _ _ ⟨h, hh, e⟩ => Quotient.sound (Or.inr ⟨h, hh, by rw [← e]; rfl⟩)

theorem collapseClass_orbitPoint (a : D.SpherePoint q) :
    S.collapseClass (Prod.map id (coordinateSphere ι q).symm (S.orbitPoint a)) =
      Quotient.mk _ a := by
  obtain ⟨e, f, v⟩ := a
  exact congrArg (fun v => (Quotient.mk _ (e, f, v) : Quotient (S.sphereSetoid q)))
    ((coordinateSphere ι q).apply_symm_apply v)

theorem isQuotientMap_id_prodMap :
    Topology.IsQuotientMap
      (Prod.map id (coordinateSphere ι q).symm ∘ S.orbitPoint (q := q)) :=
  ((Homeomorph.refl _).prodCongr (coordinateSphere ι q).symm).isQuotientMap.comp
    S.isQuotientMap_orbitPoint

theorem continuous_collapseClass : Continuous (S.collapseClass (q := q)) :=
  S.isQuotientMap_id_prodMap.continuous_iff.2
    (continuous_quotient_mk'.congr fun a => (S.collapseClass_orbitPoint a).symm)

/-- The map onto a level of the source, as a continuous map. -/
def levelCollapse (q : ℕ) :
    C(Quotient (S.orbitSetoid q) × SphereWedge (Fintype.card (ι ⊕ Fin q)) Unit,
      S.sphereSource.space (q + 1)) :=
  ⟨S.collapseClass, S.continuous_collapseClass⟩

/-- A level of the source is the base times the sphere with the base times infinity collapsed. -/
theorem isBaseCollapse_levelCollapse (q : ℕ) :
    CubeLoop.IsBaseCollapse (S.levelCollapse q) (S.sphereSource.base (q + 1)) := by
  refine ⟨?_, fun b => ?_, fun a c h => ?_⟩
  · refine Topology.IsQuotientMap.of_comp (S.isQuotientMap_id_prodMap.continuous)
      (S.levelCollapse q).continuous ?_
    exact (funext S.collapseClass_orbitPoint : S.collapseClass ∘
      (Prod.map id (coordinateSphere ι q).symm ∘ S.orbitPoint) = _) ▸ isQuotientMap_quotient_mk'
  · induction b using Quotient.inductionOn with
    | _ b => exact Quotient.sound (Or.inl ⟨coordinateSphere_base ι q, rfl⟩)
  · obtain ⟨⟨a⟩, u⟩ := a
    obtain ⟨⟨c⟩, v⟩ := c
    rcases Quotient.exact h with ⟨hu, hv⟩ | ⟨g, hg, e⟩
    · have hu' := (coordinateSphere ι q).injective (hu.trans (coordinateSphere_base ι q).symm)
      have hv' := (coordinateSphere ι q).injective (hv.trans (coordinateSphere_base ι q).symm)
      exact ⟨hu'.trans hv'.symm, fun hne => absurd hu' hne⟩
    · obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
      obtain ⟨e₂, e₃⟩ := Prod.mk.inj e₂
      exact ⟨(coordinateSphere ι q).injective e₃,
        fun _ => Quotient.sound ⟨g, hg, Prod.ext e₁ e₂⟩⟩

/-- The source of the family of spheres has no stable homotopy below the bottom degree. -/
theorem subsingleton_sphereSource {k : ℤ} (hk : k < (Fintype.card ι : ℤ) - 1) :
    Subsingleton (S.sphereSource.StableHomotopyGroup k) := by
  refine subsingleton_of_forall_eq 0 fun c => ?_
  obtain ⟨N₀, hN⟩ := exists_rep_at c
  have h : ((((N₀ + k.natAbs + 1 : ℕ) : ℤ) + k).toNat : ℤ) = ((N₀ + k.natAbs) + 1 : ℕ) + k := by
    omega
  obtain ⟨f, rfl⟩ := hN _ _ h (by omega)
  refine (Quot.sound (Step.homotopic h ((S.isBaseCollapse_levelCollapse _).homotopic_const_of_lt
    ?_ f))).trans (mk_const_eq h _)
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

/-- A translated loop is the loop translated by the corresponding map of the base. -/
theorem smulSphereClass_levelCollapse (g : S.symmetries)
    (b : UniversalSpace D.K × Frame ι q) (w : SphereWedge (Fintype.card (ι ⊕ Fin q)) Unit) :
    S.smulSphereClass g (S.levelCollapse q (S.orbitClass b, w)) =
      S.levelCollapse q (S.orbitClass ((g : D.K) • b.1, D.ρ (g : D.K) • b.2), w) := rfl

/-- The symmetries fix every class of the bottom degree. -/
theorem stableHomotopyMap_sphereSmulHom (g : S.symmetries) {k : ℤ}
    (hk : k = (Fintype.card ι : ℤ) - 1) (c : S.sphereSource.StableHomotopyGroup k) :
    stableHomotopyMap (S.sphereSmulHom g) k c = c := by
  obtain ⟨N₀, hN⟩ := exists_rep_at c
  let q := N₀ + 2 * Fintype.card ι
  have h : (Fintype.card (ι ⊕ Fin q) : ℤ) = (q + 1 : ℕ) + k := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  obtain ⟨f, rfl⟩ := hN _ _ h (by omega)
  have := S.pathConnectedSpace_orbits (q := q) (by omega)
  refine Quot.sound (Step.homotopic h ?_)
  exact (S.isBaseCollapse_levelCollapse q).homotopic_map ((S.sphereSmulHom g).app (q + 1))
    ((S.sphereSmulHom g).map_base (q + 1))
    (Quotient.map (fun b => ((g : D.K) • b.1, D.ρ (g : D.K) • b.2)) fun a b ⟨x, hx, e⟩ =>
      ⟨g * x * (g : D.K)⁻¹, (g.2.1 x).2 hx, by
        simp [← e, ← mul_smul, ← map_mul]⟩)
    (fun b w => by
      induction b using Quotient.inductionOn with
      | _ b => exact S.smulSphereClass_levelCollapse g b w) f

/-- An action through symmetries is trivial on the bottom degree of the source. -/
theorem stableHomotopyMap_borelSource {Q : Type} [Group Q] [Finite Q] (r : Q →* S.symmetries)
    (x : Q) {k : ℤ} (hk : k = (Fintype.card ι : ℤ) - 1)
    (c : (S.borelSource r).V.StableHomotopyGroup k) :
    stableHomotopyMap ((S.borelSource r).ρ x) k c = c :=
  S.stableHomotopyMap_sphereSmulHom (r x) hk c

end ThomDatum.SphereFibration

end StableHomotopy

end Canon
