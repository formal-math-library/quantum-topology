import Canon.Published2.Coinduced.Basic
import Canon.Published2.HomotopyFixedPoints.FixedPoints

/-!
# Tests for coinduced simplicial sets
-/

namespace Published2.Coinduced.BasicTests

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
open Published2.SimplicialGroup HomotopyFixedPoints

universe u

section General

variable {H G : SSet.{u}} [GrpObj H] [GrpObj G] (φ : H ⟶ G) [IsMonHom φ]
  (Y : SSet.{u}) [ModObj H Y]

/-- In terms of `g ↦ f(g⁻¹)` the coinduced simplicial set consists of the equivariant maps from `G`
to `Y`, the group `H` acting on `G` by left multiplication. -/
theorem exists_iff_mem_equivariantHom {n : SimplexCategoryᵒᵖ} (a : ((ihom G).obj Y).obj n) :
    letI := ModObj.regular G
    letI := Mod.scalarRestriction φ G
    (∃ f : (coinduced φ Y).toSSet.obj n, ∀ (c : SimplexCategoryᵒᵖ) (b : n ⟶ c) (g : G.obj c),
      f.1.app c b g = a.app c b (invApp G g)) ↔ a ∈ (equivariantHom H G Y).obj n := by
  constructor
  · rintro ⟨f, hf⟩ c b h g
    have e := f.2 c b (invApp G g) h
    rw [hf, hf, app_invApp, ← invApp_mulApp_rev, invApp_invApp, invApp_invApp] at e
    exact e
  · intro ha
    refine ⟨⟨{ app := fun c b => ↾fun g => a.app c b (invApp G g)
               naturality := fun {c d} θ b => ?_ }, fun c b g h => ?_⟩, fun _ _ _ => rfl⟩
    · ext g
      exact (congrArg (a.app d (b ≫ θ)) (map_invApp G θ g).symm).trans (ihom_app_map a b θ _)
    · have e := ha c b h (invApp G g)
      change a.app c b (invApp G (mulApp G g (φ.app c (invApp H h)))) =
        smulApp H Y h (a.app c b (invApp G g))
      rw [invApp_mulApp_rev, app_invApp, invApp_invApp]
      exact e

/-- The fixed points of the coinduced simplicial set are the fixed points of `Y`, a map being given
by its value at the unit. -/
theorem mem_fixedPoints_iff {n : SimplexCategoryᵒᵖ} (y : Y.obj n) :
    y ∈ (fixedPoints H Y).obj n ↔ ∃! f : (coinduced φ Y).toSSet.obj n,
      f ∈ (fixedPoints G (coinduced φ Y).toSSet).obj n ∧ f.1.app n (𝟙 n) (oneApp G n) = y := by
  have key (f : (coinduced φ Y).toSSet.obj n)
      (hf : f ∈ (fixedPoints G (coinduced φ Y).toSSet).obj n)
      (c : SimplexCategoryᵒᵖ) (b : n ⟶ c) (g : G.obj c) :
      f.1.app c b g = Y.map b (f.1.app n (𝟙 n) (oneApp G n)) := by
    have h := congrArg (fun f => f.1.app c (𝟙 c) g) (hf c b g)
    change f.1.app c (b ≫ 𝟙 c) (mulApp G (invApp G (G.map (𝟙 c) g)) g) =
      f.1.app c (b ≫ 𝟙 c) g at h
    rw [Category.comp_id, Functor.map_id_apply, invApp_mulApp] at h
    rw [← h, ← map_oneApp G b]
    exact ihom_app_map_id f.1 b (oneApp G n)
  constructor
  · intro hy
    refine ⟨⟨{ app := fun c b => ↾fun _ => Y.map b y
               naturality := fun θ b => ?_ }, fun c b _ h => (hy c b h).symm⟩,
      ⟨fun c b g => rfl, Functor.map_id_apply Y n y⟩, fun f hf => ?_⟩
    · ext
      exact Functor.map_comp_apply Y b θ y
    · refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
      ext g
      exact (key f hf.1 c b g).trans (congrArg (Y.map b) hf.2)
  · rintro ⟨f, ⟨hf, rfl⟩, -⟩ c b h
    exact (congrArg (smulApp H Y h) (key f hf c b (oneApp G c))).symm.trans
      ((f.2 c b (oneApp G c) h).symm.trans (key f hf c b _))

/-- Coinduction is right adjoint to restriction.  A map `X → Y` from a simplicial set with an action
of `G` is `H`-equivariant exactly when it is a `G`-equivariant map to the coinduced simplicial set
with its values taken at the unit, and this map is unique. -/
theorem isModHom_iff_existsUnique {X : SSet.{u}} [ModObj G X] (q : X ⟶ Y) :
    letI := Mod.scalarRestriction φ X
    IsModHom H q ↔ ∃! r : X ⟶ (coinduced φ Y).toSSet, IsModHom G r ∧
      ∀ n x, (r.app n x).1.app n (𝟙 n) (oneApp G n) = q.app n x := by
  let _ := Mod.scalarRestriction φ X
  constructor
  · intro hq
    let f : X ⟶ (ihom G).obj Y :=
      MonoidalClosed.curry (((GrpObj.inv : G ⟶ G) ▷ X) ≫ ModObj.smul (M := G) (X := X) ≫ q)
    have hf (n : SimplexCategoryᵒᵖ) (x : X.obj n) : f.app n x ∈ (coinduced φ Y).obj n := by
      intro c b g h
      refine Eq.trans (congrArg (q.app c) ?_) ((isModHom_iff_smulApp H X Y q).1 hq c h
        (smulApp G X (invApp G g) (X.map b x)))
      change smulApp G X (invApp G (mulApp G g (φ.app c (invApp H h)))) (X.map b x) =
        smulApp G X (φ.app c h) (smulApp G X (invApp G g) (X.map b x))
      rw [invApp_mulApp_rev, app_invApp, invApp_invApp, mulApp_smulApp]
    refine ⟨SSet.Subcomplex.lift f (by rintro n _ ⟨x, rfl⟩; exact hf n x), ⟨?_, fun n x => ?_⟩, ?_⟩
    · refine (isModHom_iff_smulApp G X _ _).2 fun n γ x => ?_
      refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
      ext g
      change q.app c (smulApp G X (invApp G g) (X.map b (smulApp G X γ x))) =
        q.app c (smulApp G X (invApp G (mulApp G (invApp G (G.map b γ)) g)) (X.map b x))
      rw [map_smulApp, invApp_mulApp_rev, invApp_invApp, mulApp_smulApp]
    · change q.app n (smulApp G X (invApp G (oneApp G n)) (X.map (𝟙 n) x)) = q.app n x
      rw [invApp_oneApp, oneApp_smulApp, Functor.map_id_apply]
    · rintro r ⟨hr, hrq⟩
      ext n x
      refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
      ext g
      change (r.app n x).1.app c b g = q.app c (smulApp G X (invApp G g) (X.map b x))
      rw [← hrq, (isModHom_iff_smulApp G X _ r).1 hr]
      have e : r.app c (X.map b x) = (coinduced φ Y).toSSet.map b (r.app n x) :=
        congrArg (fun f => f x) (r.naturality b)
      rw [e]
      change _ = (r.app n x).1.app c (b ≫ 𝟙 c)
        (mulApp G (invApp G (G.map (𝟙 c) (invApp G g))) (oneApp G c))
      rw [Category.comp_id, Functor.map_id_apply, invApp_invApp, mulApp_oneApp]
  · rintro ⟨r, ⟨hr, hrq⟩, -⟩
    refine (isModHom_iff_smulApp H X Y q).2 fun c h x => ?_
    rw [← hrq, ← hrq, ← (r.app c x).2 c (𝟙 c) (oneApp G c) h, oneApp_mulApp, app_invApp]
    refine (congrArg (fun f => f.1.app c (𝟙 c) (oneApp G c))
      ((isModHom_iff_smulApp G X _ r).1 hr c (φ.app c h) x)).trans ?_
    change (r.app c x).1.app c (𝟙 c)
      (mulApp G (invApp G (G.map (𝟙 c) (φ.app c h))) (oneApp G c)) = _
    rw [Functor.map_id_apply, mulApp_oneApp]

end General

section Discrete

variable (Δ Γ S : Type u) [Group Δ] [Group Γ] [MulAction Δ S] (i : Δ →* Γ)

/-- A homomorphism of groups is one of constant simplicial groups. -/
instance isMonHom_discrete : IsMonHom (discreteSSetMap i) where
  one_hom := by
    ext n x
    exact map_one i
  mul_hom := by
    ext n x
    exact map_mul i (discreteSSet.toPoint x.1) (discreteSSet.toPoint x.2)

/-- For discrete groups and a set `S` the coinduced object consists of the functions `f` with
`f (γ δ⁻¹) = δ f(γ)`. -/
theorem exists_discrete_iff (f : Γ → S) (n : SimplexCategoryᵒᵖ) :
    (∃ x : (coinduced (discreteSSetMap i) (discreteSSet S)).toSSet.obj n,
      x.1 = Functor.HomObj.ofNatTrans (discreteSSetMap f)) ↔
      ∀ (γ : Γ) (δ : Δ), f (γ * (i δ)⁻¹) = δ • f γ := by
  constructor
  · rintro ⟨x, hx⟩ γ δ
    have h := x.2 n (𝟙 n) γ δ
    rw [hx] at h
    exact (congrArg (fun z => f (γ * z)) (map_inv i δ).symm).trans h
  · intro h
    refine ⟨⟨_, fun c b γ δ => ?_⟩, rfl⟩
    exact (congrArg (fun z => f (discreteSSet.toPoint γ * z))
      (map_inv i (discreteSSet.toPoint δ))).trans (h _ _)

end Discrete

end Published2.Coinduced.BasicTests
