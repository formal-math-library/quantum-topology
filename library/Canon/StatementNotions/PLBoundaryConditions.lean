/-
Boundary conditions on cylinders and on manifolds with collars.
-/
import Canon.StatementNotions.PLUnion

/-!
# Boundary conditions on cylinders and collars

The boundary of a cylinder `Y × J`, and of a manifold with a collar `Y × J`, consists of a part `B`,
of an end that is a copy of `Y`, and of the side `∂Y × J`.  The boundary conditions with prescribed
restrictions to the first two parts have the product field of a fixed field `d` on `∂Y` on the side.

## Main definitions

* `PLBlob.SystemOfFields.boundaryConditions`: the boundary conditions.
-/

open CategoryTheory Set

noncomputable section

namespace PLBlob.SystemOfFields

variable {n k l : ℕ} (S : SystemOfFields n) {X X' : Manifold (k + 1)} {Y : Manifold k}
  {B Z : Manifold l}

/-- Let the boundary of `X` consist of the images of `β : B → X`, of an end `τ : Y → X` and of a
side `σ : ∂Y × J → X`.  The **boundary conditions** on `X` that restrict to `b` and to `a`, and to
the product field of `d` on the side. -/
def boundaryConditions (J : OneBall) (β : B → X) (τ : Y → X) (σ : Y.bdry.cylinder J → X)
    (b : S.Field B) (a : S.Field Y) (d : S.Field Y.bdry) : Set (S.Field X.boundary) :=
  {c | S.RestrictsBd β c b ∧ S.RestrictsBd τ c a ∧
    ∃ z, S.Restricts (Y.bdry.cylinderProj J) d z ∧ S.RestrictsBd σ c z}

variable {S}

theorem map_mem_boundaryConditions {J J' : OneBall} (f : J ⟶ J') (e : X.Homeo X') {β : B → X}
    {τ : Y → X} {σ : Y.bdry.cylinder J → X} {σ' : Y.bdry.cylinder J' → X'}
    (hσ : σ' ∘ Y.bdry.cylinderHomeo f = e ∘ σ) {b : S.Field B} {a : S.Field Y}
    {d : S.Field Y.bdry} {c : S.Field X.boundary} (hc : c ∈ S.boundaryConditions J β τ σ b a d) :
    S.map e.boundary c ∈ S.boundaryConditions J' (e ∘ β) (e ∘ τ) σ' b a d := by
  obtain ⟨hb, ha, z, hz, hcz⟩ := hc
  refine ⟨hb.map e, ha.map e, S.map (Y.bdry.cylinderHomeo f) z, ?_, ?_⟩
  · have h := S.restricts_comp hz (S.restricts_map_symm (Y.bdry.cylinderHomeo f) z)
    have : Y.bdry.cylinderProj J ∘ (Y.bdry.cylinderHomeo f).symm = Y.bdry.cylinderProj J' := rfl
    exact this ▸ h
  · obtain ⟨g, hg, hgz⟩ := hcz.map e
    refine ⟨g ∘ (Y.bdry.cylinderHomeo f).symm, funext fun q => ?_,
      S.restricts_comp hgz (S.restricts_map_symm _ z)⟩
    have h1 := congrFun hg ((Y.bdry.cylinderHomeo f).symm q)
    have h2 := congrFun hσ ((Y.bdry.cylinderHomeo f).symm q)
    simp only [Function.comp_apply, PLHomeo.apply_symm_apply] at h1 h2 ⊢
    rw [h1, h2]

end PLBlob.SystemOfFields

end
