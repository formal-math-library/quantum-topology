/-
The quasi-coherent sheaf of an equivariant module on the quotient stack of a representation variety.
-/
import Canon.CharacterStack.QCoh
import Canon.Lemmas.Published5.Conjugation
import Canon.Lemmas.Published5.TorsorInvariants
import Canon.Published5.HomQuotientStack

/-!
# The sheaf of an equivariant module

Let `G = Spec H` be an affine group scheme over a field `k` and let `Γ` be a group.  A point of the
quotient stack `[Hom(Γ, G) / G]` over `R` is a `G`-torsor `P` over `Spec R` with an equivariant map
to the representation variety `Hom(Γ, G)`.  An equivariant module on the representation variety is
pulled back along this map to an equivariant module on `P`, and its invariant elements are a module
over `R`.  These modules form a quasi-coherent sheaf on the quotient stack, by descent along
torsors.

## Main definitions

* `Published5.EquivariantModule.Pullback M y`: the pullback of an equivariant module to the torsor
  of a point `y`.
* `Published5.EquivariantModule.toSheaf`: the functor from equivariant modules to quasi-coherent
  sheaves.
-/

open AffineGroup CategoryTheory CharacterStack TensorProduct

universe u

noncomputable section

namespace Published5

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Γ : Type u} [Group Γ] {R : Type u} [CommRing R] [Algebra k R]
  {S : Type u} [CommRing S] [Algebra k S]

/-- The functions on the torsor of a point `y` of the quotient stack `[Hom(Γ, G) / G]` are an
algebra over the functions on the representation variety: these are pulled back along the
equivariant map from the torsor to the representation variety. -/
instance instAlgebraTorsor (y : HomQuotientPoint k H Γ R) :
    Algebra (HomCoordinateRing k H Γ) y.torsor.carrier :=
  (HomCoordinateRing.eval y.rep).toAlgebra

instance instIsScalarTowerTorsor (y : HomQuotientPoint k H Γ R) :
    IsScalarTower k (HomCoordinateRing k H Γ) y.torsor.carrier :=
  .of_algebraMap_eq fun c => ((HomCoordinateRing.eval y.rep).commutes c).symm

/-- The map from the torsor to the representation variety is equivariant. -/
theorem coact_algebraMap (y : HomQuotientPoint k H Γ R) (f : HomCoordinateRing k H Γ) :
    y.torsor.coact (algebraMap (HomCoordinateRing k H Γ) y.torsor.carrier f) =
      Algebra.TensorProduct.map (IsScalarTower.toAlgHom k (HomCoordinateRing k H Γ)
        y.torsor.carrier) (AlgHom.id k H) (conjugation k H Γ f) :=
  coact_eval_rep y f

/-- A map of points of the quotient stack is linear over the functions on the representation
variety. -/
def torsorMap {x : HomQuotientPoint k H Γ S} {y : HomQuotientPoint k H Γ R} {f : S →ₐ[k] R}
    {φ : x.torsor.carrier →ₐ[k] y.torsor.carrier} (hφ : HomQuotientPoint.IsHom f x y φ) :
    x.torsor.carrier →ₐ[HomCoordinateRing k H Γ] y.torsor.carrier :=
  { φ with
    commutes' := fun a => by
      have h : φ.comp (HomCoordinateRing.eval x.rep) = HomCoordinateRing.eval y.rep :=
        HomCoordinateRing.algHom_ext fun γ => by
          rw [Points.map_comp, HomCoordinateRing.map_eval_universal,
            HomCoordinateRing.map_eval_universal, hφ.2]
      exact AlgHom.congr_fun h a }

namespace EquivariantModule

/-- The **pullback** of an equivariant module to the torsor of a point `y` of the quotient stack:
the extension of scalars to the functions on the torsor. -/
abbrev Pullback (M : EquivariantModule k H Γ) (y : HomQuotientPoint k H Γ R) : Type u :=
  y.torsor.carrier ⊗[HomCoordinateRing k H Γ] M.rep.carrier

namespace Pullback

variable (M : EquivariantModule k H Γ) (y : HomQuotientPoint k H Γ R)

/-- The diagonal coaction on the pullback. -/
def coact : Pullback M y →ₗ[k] Pullback M y ⊗[k] H :=
  diagonalCoact (conjugation k H Γ) y.torsor.coact M.rep.coact (coact_algebraMap y) M.coact_smul

theorem isSemilinear_coact : IsSemilinear y.torsor (coact M y) :=
  diagonalCoact_smul (conjugation k H Γ) y.torsor.coact M.rep.coact (coact_algebraMap y)
    M.coact_smul

/-- The functions on the base act on the invariant elements. -/
theorem coact_str_smul (r : R) {n : Pullback M y} (hn : coact M y n = n ⊗ₜ[k] (1 : H)) :
    coact M y (y.torsor.str r • n) = (y.torsor.str r • n) ⊗ₜ[k] (1 : H) := by
  rw [isSemilinear_coact, y.torsor.coact_str, hn, tensorSMul_tmul, mul_one]

theorem coassoc_coact (n : Pullback M y) :
    TensorProduct.assoc k (Pullback M y) H H ((coact M y).rTensor H (coact M y n)) =
      (Coalgebra.comul (R := k) (A := H)).lTensor (Pullback M y) (coact M y n) :=
  diagonalCoact_coassoc (conjugation k H Γ) y.torsor.coact M.rep.coact (coact_algebraMap y)
    M.coact_smul y.torsor.coassoc M.rep.coassoc_apply n

theorem counit_coact (n : Pullback M y) :
    (Coalgebra.counit (R := k) (A := H)).lTensor (Pullback M y) (coact M y n) =
      n ⊗ₜ[k] (1 : k) :=
  diagonalCoact_counit (conjugation k H Γ) y.torsor.coact M.rep.coact (coact_algebraMap y)
    M.coact_smul y.torsor.counit M.rep.counit_apply n

variable {y} {x : HomQuotientPoint k H Γ S} {f : S →ₐ[k] R}
  {φ : x.torsor.carrier →ₐ[k] y.torsor.carrier} (hφ : HomQuotientPoint.IsHom f x y φ)

/-- The map of the pullbacks of a module along a map of points. -/
def map : Pullback M x →ₗ[k] Pullback M y :=
  ((torsorMap hφ).toLinearMap.rTensor M.rep.carrier).restrictScalars k

theorem map_smul (b : x.torsor.carrier) (n : Pullback M x) :
    map M hφ (b • n) = φ b • map M hφ n :=
  rTensor_smul (torsorMap hφ) b n

theorem coact_map (n : Pullback M x) :
    coact M y (map M hφ n) = (map M hφ).rTensor H (coact M x n) :=
  diagonalCoact_rTensor (conjugation k H Γ) x.torsor.coact M.rep.coact (coact_algebraMap x)
    (coact_algebraMap y) M.coact_smul (torsorMap hφ) hφ.1.2 n

theorem map_id (n : Pullback M x) : map M (HomQuotientPoint.IsHom.id x) n = n :=
  LinearMap.rTensor_id_apply _ _ n

theorem map_comp {T : Type u} [CommRing T] [Algebra k T] {z : HomQuotientPoint k H Γ T}
    {g : R →ₐ[k] T} {ψ : y.torsor.carrier →ₐ[k] z.torsor.carrier}
    (hψ : HomQuotientPoint.IsHom g y z ψ) (n : Pullback M x) :
    map M (hφ.comp hψ) n = map M hψ (map M hφ n) :=
  LinearMap.rTensor_comp_apply M.rep.carrier (torsorMap hψ).toLinearMap (torsorMap hφ).toLinearMap n

/-- The pullback to the torsor of the target is the extension of scalars of the pullback to the
torsor of the source. -/
theorem existsUnique_lift (X : Type u) [AddCommGroup X] [Module y.torsor.carrier X]
    (g : Pullback M x →+ X) (hg : ∀ b n, g (b • n) = φ b • g n) :
    ∃! h : Pullback M y →ₗ[y.torsor.carrier] X, ∀ n, h (map M hφ n) = g n :=
  existsUnique_lift_rTensor (torsorMap hφ) g hg

/-- The map of the pullbacks of a map of equivariant modules. -/
def mapModule {M N : EquivariantModule k H Γ} (α : M ⟶ N) (y : HomQuotientPoint k H Γ R) :
    Pullback M y →ₗ[k] Pullback N y :=
  (α.1.baseChange y.torsor.carrier).restrictScalars k

theorem mapModule_smul {M N : EquivariantModule k H Γ} (α : M ⟶ N) (b : y.torsor.carrier)
    (n : Pullback M y) : mapModule α y (b • n) = b • mapModule α y n :=
  (α.1.baseChange y.torsor.carrier).map_smul b n

theorem coact_mapModule {M N : EquivariantModule k H Γ} (α : M ⟶ N) (n : Pullback M y) :
    coact N y (mapModule α y n) = (mapModule α y).rTensor H (coact M y n) :=
  diagonalCoact_lTensor (conjugation k H Γ) y.torsor.coact M.rep.coact (coact_algebraMap y)
    M.coact_smul N.coact_smul α.1 α.2 n

theorem mapModule_map {M N : EquivariantModule k H Γ} (α : M ⟶ N) (n : Pullback M x) :
    mapModule α y (map M hφ n) = map N hφ (mapModule α x n) :=
  LinearMap.congr_fun ((LinearMap.lTensor_comp_rTensor _ (torsorMap hφ).toLinearMap α.1).trans
    (LinearMap.rTensor_comp_lTensor _ (torsorMap hφ).toLinearMap α.1).symm) n

theorem mapModule_id (n : Pullback M y) : mapModule (𝟙 M) y n = n :=
  LinearMap.lTensor_id_apply _ _ n

theorem mapModule_comp {M N P : EquivariantModule k H Γ} (α : M ⟶ N) (β : N ⟶ P)
    (n : Pullback M y) : mapModule (α ≫ β) y n = mapModule β y (mapModule α y n) :=
  LinearMap.lTensor_comp_apply y.torsor.carrier β.1 α.1 n

end Pullback

/-- The **sections** over a point `y` of the quotient stack of the sheaf of an equivariant module:
the invariant elements of the pullback to the torsor of `y`, on which the functions on the base act
through the functions on the torsor. -/
def sections (M : EquivariantModule k H Γ) (y : HomQuotientPoint k H Γ R) : ModuleCat.{u} R :=
  let _ : Module R (Pullback M y) := Module.compHom _ y.torsor.str.toRingHom
  let invariants : Submodule R (Pullback M y) :=
    { carrier := {n | Pullback.coact M y n = n ⊗ₜ[k] (1 : H)}
      zero_mem' := (map_zero _).trans (zero_tmul _ _).symm
      add_mem' := fun hm hn =>
        (map_add _ _ _).trans ((congrArg₂ _ hm hn).trans (add_tmul _ _ _).symm)
      smul_mem' := fun r _ hn => Pullback.coact_str_smul M y r hn }
  ModuleCat.of R invariants

/-- The restriction of sections along a map of points. -/
def restrict (M : EquivariantModule k H Γ) {x : HomQuotientPoint k H Γ S}
    {y : HomQuotientPoint k H Γ R} {f : S →ₐ[k] R} {φ : x.torsor.carrier →ₐ[k] y.torsor.carrier}
    (hφ : HomQuotientPoint.IsHom f x y φ) : sections M x →ₛₗ[f.toRingHom] sections M y where
  toFun n := ⟨Pullback.map M hφ n.1, (Pullback.coact_map M hφ n.1).trans
    (congrArg ((Pullback.map M hφ).rTensor H) n.2)⟩
  map_add' m n := Subtype.ext (map_add (Pullback.map M hφ) m.1 n.1)
  map_smul' r n := Subtype.ext ((Pullback.map_smul M hφ (x.torsor.str r) n.1).trans
    (congrArg (· • Pullback.map M hφ n.1) (hφ.1.1 r)))

theorem existsUnique_lift (M : EquivariantModule k H Γ) {x : HomQuotientPoint k H Γ S}
    {y : HomQuotientPoint k H Γ R} {f : S →ₐ[k] R} {φ : x.torsor.carrier →ₐ[k] y.torsor.carrier}
    (hφ : HomQuotientPoint.IsHom f x y φ) (P : ModuleCat.{u} R)
    (g : sections M x →ₛₗ[f.toRingHom] P) :
    ∃! h : sections M y →ₗ[R] P, ∀ m, h (restrict M hφ m) = g m :=
  Invariants.existsUnique_lift (Pullback.isSemilinear_coact M x) (Pullback.isSemilinear_coact M y)
    (Pullback.coassoc_coact M x) (Pullback.counit_coact M x) (Pullback.coassoc_coact M y)
    (Pullback.counit_coact M y) hφ.1 (Pullback.map M hφ) (Pullback.map_smul M hφ)
    (Pullback.coact_map M hφ) (fun X _ _ => Pullback.existsUnique_lift M hφ X) P g

/-- The map of sections of a map of equivariant modules. -/
def mapSections {M N : EquivariantModule k H Γ} (α : M ⟶ N) (y : HomQuotientPoint k H Γ R) :
    sections M y →ₗ[R] sections N y where
  toFun n := ⟨Pullback.mapModule α y n.1, (Pullback.coact_mapModule α n.1).trans
    (congrArg ((Pullback.mapModule α y).rTensor H) n.2)⟩
  map_add' m n := Subtype.ext (map_add (Pullback.mapModule α y) m.1 n.1)
  map_smul' r n := Subtype.ext (Pullback.mapModule_smul α (y.torsor.str r) n.1)

/-- The **sheaf of an equivariant module**: the functor from the equivariant modules on the
representation variety `Hom(Γ, G)`, the modules over its functions in the category of
representations of `G`, to the quasi-coherent sheaves on the quotient stack `[Hom(Γ, G) / G]`.

A point of the quotient stack over `R` is a `G`-torsor `P` over `Spec R` with a `G`-equivariant map
from `P` to `Hom(Γ, G)`.  The module over this point of the sheaf of `M` consists of the
`G`-invariant elements of the pullback of `M` along the map to `Hom(Γ, G)`, on which `G` acts
diagonally; the restriction along a map of points is the pullback along the map of the torsors.  For
the trivial torsor and the map given by a homomorphism `Γ → G(R)`, the module is the extension of
scalars of `M` along the evaluation of functions at the homomorphism.

See more: bzbj-integrating-quantum-groups p.10; bzbj-integrating-quantum-groups p.49
Convention: Γ is any group, where the source has the fundamental group of a surface; G is any affine group scheme over k. -/
def toSheaf : EquivariantModule k H Γ ⥤ (HomQuotientStack k H Γ).QCoh where
  obj M :=
    { module := fun x => sections M (R := x.1) x.2
      map := fun {x y} φ => restrict M (x := x.2) (y := y.2) φ.2
      map_id := fun _ n => Subtype.ext (Pullback.map_id M n.1)
      map_comp := fun φ ψ n => Subtype.ext (Pullback.map_comp M φ.2 ψ.2 n.1)
      cartesian := fun φ P g => existsUnique_lift M φ.2 P g }
  map α := ⟨fun x => mapSections α x.2, fun φ n => Subtype.ext (Pullback.mapModule_map φ.2 α n.1)⟩
  map_id _ := Subtype.ext <| funext fun _ => LinearMap.ext fun n =>
    Subtype.ext (Pullback.mapModule_id _ n.1)
  map_comp α β := Subtype.ext <| funext fun _ => LinearMap.ext fun n =>
    Subtype.ext (Pullback.mapModule_comp α β n.1)

end EquivariantModule

end Published5
