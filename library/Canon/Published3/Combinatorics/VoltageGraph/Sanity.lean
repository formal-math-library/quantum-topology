import Canon.Published3.Combinatorics.VoltageGraph
import Canon.AlgebraicTopology.TQFT.ChernSimons.Lattice.Classical
import Mathlib.Combinatorics.Quiver.Covering
import Mathlib.Combinatorics.Quiver.Schreier
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Logic.Equiv.Prod

/-!
# Tests for voltage graphs

* The projection of the derived graph to the given graph is a covering, and a path from `a` to `b`
  lifts from the sheet `x` to the sheet that the product of its labels makes of `x`.
* Switched labels give an isomorphic derived graph, and conjugate the label of a closed path.
* A graph with one edge at each vertex: the derived graph is that of a permutation of the pairs.
* A graph with one vertex: the derived graph is a Schreier graph.
* Gauge transformations of link variables on a graph are switchings.
-/

namespace Published3.VoltageGraphSanity

open Quiver

section Switching

variable {V : Type*} [Quiver V] {G : Type*} [Group G] (α : Labelling V G)

/-- Property. The switchings are an action of the group of functions on the vertices. -/
theorem switchVoltage_one : switchVoltage 1 α = α := by
  funext a b e
  simp [switchVoltage]

/-- Property. Switching by `h` and then by `g` is switching by `g * h`. -/
theorem switchVoltage_switchVoltage (g h : V → G) :
    switchVoltage g (switchVoltage h α) = switchVoltage (g * h) α := by
  funext a b e
  simp [switchVoltage, mul_assoc]

/-- The label of a path: the product of the labels of its edges, the last edge on the left. -/
def pathVoltage {a : V} : {b : V} → Path a b → G
  | _, .nil => 1
  | _, .cons p e => α e * pathVoltage p

/-- Property. The label of a path from `a` to `b` is switched like that of an edge; for a closed
path it is conjugated. -/
theorem pathVoltage_switchVoltage (g : V → G) {a b : V} (p : Path a b) :
    pathVoltage (switchVoltage g α) p = g b * pathVoltage α p * (g a)⁻¹ := by
  induction p with
  | nil => simp [pathVoltage]
  | cons p e ih => simp [pathVoltage, ih, switchVoltage, mul_assoc]

end Switching

/-- Property. The derived graph has one vertex for each pair of a vertex and a sheet. -/
theorem card_derivedGraph {V G : Type} [Quiver.{0} V] (α : Labelling V G) (Ω : Type) :
    Nat.card (DerivedGraph α Ω) = Nat.card V * Nat.card Ω := by
  rw [← Nat.card_prod]
  exact Nat.card_congr ⟨fun x => (x.vertex, x.sheet), fun x => ⟨x.1, x.2⟩, fun _ => rfl,
    fun _ => rfl⟩

section Covering

variable {V : Type*} [Quiver V] {G : Type*} [Group G] (α : Labelling V G)
  (Ω : Type*) [MulAction G Ω]

/-- The projection of the derived graph to the given graph. -/
def projection : DerivedGraph α Ω ⥤q V where
  obj x := x.vertex
  map e := e.1

theorem star_eq {x : DerivedGraph α Ω} {b : V} {y : Ω} (e : x.vertex ⟶ b)
    (h : α e • x.sheet = y) :
    (⟨⟨b, α e • x.sheet⟩, e, rfl⟩ : Star x) = ⟨⟨b, y⟩, e, h⟩ := by
  subst h
  rfl

theorem costar_eq {y : DerivedGraph α Ω} {a : V} {x : Ω} (e : a ⟶ y.vertex)
    (h : α e • x = y.sheet) :
    (⟨⟨a, (α e)⁻¹ • y.sheet⟩, e, smul_inv_smul _ _⟩ : Costar y) = ⟨⟨a, x⟩, e, h⟩ := by
  obtain rfl := eq_inv_smul_iff.2 h
  rfl

/-- Property. The derived graph covers the given graph. -/
theorem isCovering_projection : (projection α Ω).IsCovering where
  star_bijective x := Function.bijective_iff_has_inverse.2
    ⟨fun e => ⟨⟨e.1, α e.2 • x.sheet⟩, e.2, rfl⟩, fun ⟨⟨_, _⟩, e, h⟩ => star_eq α Ω e h,
      fun _ => rfl⟩
  costar_bijective y := Function.bijective_iff_has_inverse.2
    ⟨fun e => ⟨⟨e.1, (α e.2)⁻¹ • y.sheet⟩, e.2, smul_inv_smul _ _⟩,
      fun ⟨⟨_, _⟩, e, h⟩ => costar_eq α Ω e h, fun _ => rfl⟩

/-- Property. A path in the derived graph that starts on the sheet `x` ends on the sheet that the
label of the path beneath makes of `x`. -/
theorem pathVoltage_mapPath_smul {x y : DerivedGraph α Ω} (q : Path x y) :
    pathVoltage α ((projection α Ω).mapPath q) • x.sheet = y.sheet := by
  induction q with
  | nil => exact one_smul _ _
  | cons q e ih => exact (mul_smul _ _ _).trans ((congrArg _ ih).trans e.2)

/-- Property. When the sheets above every vertex `a` are renamed by `g a`, the derived graph of `α`
becomes that of the switched labels. -/
theorem nonempty_hom_switchVoltage_iff (g : V → G) {a b : V} (x y : Ω) :
    Nonempty ((⟨a, g a • x⟩ : DerivedGraph (switchVoltage g α) Ω) ⟶ ⟨b, g b • y⟩) ↔
      Nonempty ((⟨a, x⟩ : DerivedGraph α Ω) ⟶ ⟨b, y⟩) := by
  have h (e : a ⟶ b) : switchVoltage g α e • g a • x = g b • y ↔ α e • x = y := by
    simp [switchVoltage, mul_smul]
  exact ⟨fun ⟨e, he⟩ => ⟨e, (h e).1 he⟩, fun ⟨e, he⟩ => ⟨e, (h e).2 he⟩⟩

end Covering

section Permutation

/-- The graph of a permutation `σ`, with one edge from each point `p` to `σ p`. -/
def PermGraph {P : Type*} (_σ : Equiv.Perm P) : Type _ := P

variable {P : Type*} (σ : Equiv.Perm P)

instance : Quiver (PermGraph σ) where
  Hom p q := PLift (σ p = q)

/-- Labels `ℓ p` for the edges of the graph of a permutation. -/
def permLabelling {G : Type*} (ℓ : P → G) : Labelling (PermGraph σ) G := fun p _ _ => ℓ p

variable {G : Type*} [Group G] (ℓ : P → G)

/-- Special case. On the graph of a permutation `σ` the label of the edge at `p` changes from `ℓ p`
to `g (σ p) * ℓ p * (g p)⁻¹`. -/
theorem switchVoltage_permGraph (g : P → G) :
    switchVoltage (V := PermGraph σ) g (permLabelling σ ℓ) =
      permLabelling σ fun p => g (σ p) * ℓ p * (g p)⁻¹ := by
  funext p q ⟨h⟩
  subst h
  rfl

/-- Special case. The derived graph over the graph of a permutation `σ` is the graph of the
permutation of the pairs that sends `(p, x)` to `(σ p, ℓ p • x)`. -/
theorem nonempty_hom_permGraph_iff {Ω : Type*} [MulAction G Ω] (p q : P) (x y : Ω) :
    Nonempty ((⟨p, x⟩ : DerivedGraph (permLabelling σ ℓ) Ω) ⟶ ⟨q, y⟩) ↔
      σ.prodShear (fun p => MulAction.toPerm (ℓ p)) (p, x) = (q, y) :=
  ⟨fun ⟨⟨h⟩, h'⟩ => Prod.ext h h', fun h => ⟨⟨(Prod.ext_iff.1 h).1⟩, (Prod.ext_iff.1 h).2⟩⟩

end Permutation

section OneVertex

/-- Value. Over a loop labelled by the rotation of three sheets the edges go from each sheet to the
next one: there is one from the sheet `0` to the sheet `1`, and none back. -/
theorem hom_rotation (α : Labelling (SingleObj Unit) (Equiv.Perm (Fin 3)))
    (h : ∀ a b e, @α a b e = finRotate 3) :
    Nonempty ((⟨SingleObj.star Unit, 0⟩ : DerivedGraph α (Fin 3)) ⟶ ⟨SingleObj.star Unit, 1⟩) ∧
      IsEmpty ((⟨SingleObj.star Unit, 1⟩ : DerivedGraph α (Fin 3)) ⟶ ⟨SingleObj.star Unit, 0⟩) := by
  obtain rfl : α = fun _ _ _ => finRotate 3 := by
    funext a b e
    exact h a b e
  exact ⟨⟨⟨(), by decide⟩⟩, ⟨fun e =>
    absurd (show finRotate 3 • (1 : Fin 3) = 0 from e.2) (by decide)⟩⟩

/-- Special case. Over a graph with one vertex the derived graph is the Schreier graph. -/
theorem nonempty_hom_iff_schreierGraph {G Ω S : Type*} [Group G] [MulAction G Ω]
    (α : Labelling (SingleObj S) G) (x y : Ω) :
    Nonempty ((⟨SingleObj.star S, x⟩ : DerivedGraph α Ω) ⟶ ⟨SingleObj.star S, y⟩) ↔
      Nonempty ((⟨x⟩ : SchreierGraph Ω (@α (SingleObj.star S) (SingleObj.star S))) ⟶ ⟨y⟩) :=
  ⟨fun ⟨s, h⟩ => ⟨s, congrArg SchreierGraph.ofVertex h⟩,
    fun ⟨s, h⟩ => ⟨s, congrArg SchreierGraph.toVertex h⟩⟩

end OneVertex

section Gauge

/-- Value. A trivial label on the edge from `0` to `1` becomes the quotient of the values of `g`. -/
theorem switchVoltage_trivial : switchVoltage (V := Fin 2) ![1, finRotate 3] (fun _ _ _ => 1)
    (CategoryTheory.homOfLE (Fin.zero_le 1)) = finRotate 3 := by
  decide

/-- The directed graph of the links of `Γ`, each from its source to its target. -/
def LinkQuiver {V L : Type*} (_Γ : LinkGraph V L) : Type _ := V

variable {V L G : Type*} [Group G] (Γ : LinkGraph V L)

instance : Quiver (LinkQuiver Γ) where
  Hom a b := {i : L // Γ.source i = a ∧ Γ.target i = b}

/-- The labels that link variables `U` give to the edges: each edge gets the inverse of its link
variable, which is the link variable of the reversed link. -/
def linkLabelling (U : L → G) : Labelling (LinkQuiver Γ) G := fun _ _ e => (U e.1)⁻¹

/-- Special case. The gauge transformation `U i ↦ (h s)⁻¹ * U i * h t` of link variables, which are
multiplied in the order of a path, is the switching of the inverse labels by the inverse of `h`. -/
theorem linkLabelling_gaugeTransform (h : V → G) (U : L → G) :
    linkLabelling Γ (Γ.gaugeTransform h U) =
      switchVoltage (V := LinkQuiver Γ) (fun v => (h v)⁻¹) (linkLabelling Γ U) := by
  funext a b ⟨i, ha, hb⟩
  subst ha hb
  simp [switchVoltage, linkLabelling, LinkGraph.gaugeTransform, mul_assoc]

end Gauge

end Published3.VoltageGraphSanity
