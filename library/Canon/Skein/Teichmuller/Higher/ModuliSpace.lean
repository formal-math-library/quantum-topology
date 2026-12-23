import Canon.Skein.Cluster.FockGoncharov.Pinning
import Canon.Skein.Teichmuller.Higher.Triangulation
import Mathlib.CategoryTheory.Action
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.GroupTheory.GroupAction.Quotient

noncomputable section
namespace HigherTeichmuller
variable {G : Type*} [Group G] {U B : Subgroup G}

def hexagonEdgeElement {o p q : (G ⧸ U) × (G ⧸ B)} (hp : p ∈ MulAction.orbit G o)
    (hq : q ∈ MulAction.orbit G o) : G :=
  (MulAction.mem_orbit_iff.mp hp).choose⁻¹ * (MulAction.mem_orbit_iff.mp hq).choose
abbrev HexagonVertex : Type := {ij : Fin 3 × Fin 3 // ij.1 ≠ ij.2}
abbrev HexagonEdge : Type := {e : HexagonVertex × HexagonVertex //
  (e.2.1.1 = e.1.1.2 ∧ e.2.1.2 = e.1.1.1) ∨ (e.2.1.1 = e.1.1.1 ∧ e.2.1.2 ≠ e.1.1.2)}
variable (G) in
abbrev GrothendieckResolution (B : Subgroup G) : Type _ := {p : G × (G ⧸ B) // p.1 • p.2 = p.2}
instance : MulAction G (GrothendieckResolution G B) where
  smul x r := ⟨(x * r.1.1 * x⁻¹, x • r.1.2), by
    simpa only [mul_smul, inv_smul_smul, smul_left_cancel_iff] using r.2⟩
  one_smul r := Subtype.ext <| Prod.ext (show 1 * r.1.1 * 1⁻¹ = _ by group) (one_smul G r.1.2)
  mul_smul x y r := Subtype.ext <| Prod.ext
    (show x * y * r.1.1 * (x * y)⁻¹ = x * (y * r.1.1 * y⁻¹) * x⁻¹ by group) (mul_smul x y r.1.2)
end HigherTeichmuller

namespace TrivalentRibbonGraph

open HigherTeichmuller
variable {G : Type*} [Group G] {Γ Γ' : TrivalentRibbonGraph}
variable (G Γ) in
@[ext] structure Connection (s : Subgroup.center G) where
  transport : Γ.Vertex × Fin 3 → G
  transport_pair : ∀ h, Γ.pair h ≠ h → transport (Γ.pair h) * transport h = s
  transport_leg : ∀ h, Γ.pair h = h → transport h = 1
instance {s : Subgroup.center G} : MulAction (Γ.Vertex → G) (Connection G Γ s) where
  smul φ A := ⟨fun h => φ (Γ.pair h).1 * A.transport h * (φ h.1)⁻¹,
    fun h hh => by
      rw [Γ.pair_involutive h]
      calc φ h.1 * A.transport (Γ.pair h) * (φ (Γ.pair h).1)⁻¹ *
            (φ (Γ.pair h).1 * A.transport h * (φ h.1)⁻¹)
          = φ h.1 * (A.transport (Γ.pair h) * A.transport h) * (φ h.1)⁻¹ := by group
        _ = s := by
          rw [A.transport_pair h hh, Subgroup.mem_center_iff.mp s.2, mul_inv_cancel_right],
    fun h hh => by rw [A.transport_leg h hh, hh]; group⟩
  one_smul A := Connection.ext <| funext fun h => show 1 * A.transport h * 1⁻¹ = _ by group
  mul_smul φ ψ A := Connection.ext <| funext fun h =>
    show φ (Γ.pair h).1 * ψ (Γ.pair h).1 * A.transport h * (φ h.1 * ψ h.1)⁻¹ =
      φ (Γ.pair h).1 * (ψ (Γ.pair h).1 * A.transport h * (ψ h.1)⁻¹) * (φ h.1)⁻¹ by group

@[simp] lemma Connection.smul_transport {s : Subgroup.center G} (φ : Γ.Vertex → G)
    (A : Connection G Γ s) (h) :
    (φ • A).transport h = φ (Γ.pair h).1 * A.transport h * (φ h.1)⁻¹ := rfl

def faceSucc (Γ : TrivalentRibbonGraph) (c : Γ.Vertex × Fin 3) : Γ.Vertex × Fin 3 :=
  Γ.pair (c.1, c.2 + 1)
def Connection.facePathTransport {s : Subgroup.center G} (A : Connection G Γ s) :
    ℕ → Γ.Vertex × Fin 3 → G
  | 0, _ => 1
  | n + 1, c => A.facePathTransport n (Γ.faceSucc c) * A.transport (c.1, c.2 + 1)
def Connection.faceMonodromy {s : Subgroup.center G} (A : Connection G Γ s)
    (c : Γ.Vertex × Fin 3) : G :=
  A.facePathTransport (Function.minimalPeriod Γ.faceSucc c) c
variable (G Γ) in
/-- A local system on the surface of the ribbon graph `Γ`, given by parallel transports along the
edges, with a flat section over the punctured boundary of the bundle with fibre `G ⧸ P`. The corners
of `Γ` are the places on the boundary; going along the boundary from a corner to the next one carries
the point of the first to that of the second. For `P = B` and `s = 1` this is a framed local system,
for `P = U` and `s = s_G` a decorated twisted one. The moduli spaces of both are the sets of orbits
`FramedModuli` and `DecoratedModuli`.
See more: fock-goncharov-moduli-local-systems p.129
See more: fock-goncharov-moduli-local-systems p.36
See more: fock-goncharov-moduli-local-systems p.41
Convention: `P = B` gives framed, `P = U` decorated local systems (twisted by `s`). Framed ones may have any monodromy in `B`, as `X_{G,Γ}` is all of `X_{G,S}` and the unipotent ones are a part of it (p. 43); decorated ones are unipotent, up to `s`, by themselves (p. 44). Moduli: orbits under gauge. -/
@[ext] structure FlaggedLocalSystem (P : Subgroup G) (s : Subgroup.center G) where
  /-- The local system. -/ conn : Connection G Γ s
  /-- The points over the corners. -/ flag : Γ.Vertex × Fin 3 → G ⧸ P
  flag_flat : ∀ c, Γ.pair (c.1, c.2 + 1) ≠ (c.1, c.2 + 1) →
    flag (Γ.faceSucc c) = conn.transport (c.1, c.2 + 1) • flag c
instance {P : Subgroup G} {s : Subgroup.center G} :
    MulAction (Γ.Vertex → G) (FlaggedLocalSystem G Γ P s) where
  smul φ L := ⟨φ • L.conn, fun c => φ c.1 • L.flag c, fun c hc => by
    show _ = (φ (Γ.pair (c.1, c.2 + 1)).1 * L.conn.transport (c.1, c.2 + 1) * (φ c.1)⁻¹) • _
    rw [L.flag_flat c hc, smul_smul, smul_smul, inv_mul_cancel_right]; rfl⟩
  one_smul L := FlaggedLocalSystem.ext (one_smul _ L.conn) (funext fun c => one_smul G (L.flag c))
  mul_smul φ ψ L := FlaggedLocalSystem.ext (mul_smul _ _ _) (funext fun c => mul_smul _ _ _)

@[simp] lemma FlaggedLocalSystem.smul_flag {P : Subgroup G} {s : Subgroup.center G}
    (φ : Γ.Vertex → G) (L : FlaggedLocalSystem G Γ P s) (c : Γ.Vertex × Fin 3) :
    (φ • L).flag c = φ c.1 • L.flag c := rfl

variable (G Γ) in
abbrev FramedModuli (B : Subgroup G) : Type _ :=
  MulAction.orbitRel.Quotient (Γ.Vertex → G) (FlaggedLocalSystem G Γ B 1)
variable (G Γ) in
abbrev DecoratedModuli (U : Subgroup G) (s : Subgroup.center G) : Type _ :=
  MulAction.orbitRel.Quotient (Γ.Vertex → G) (FlaggedLocalSystem G Γ U s)
def FlaggedLocalSystem.vertexFlags {P : Subgroup G} {s : Subgroup.center G}
    (L : FlaggedLocalSystem G Γ P s)
    (v : Γ.Vertex) : Fin 3 → G ⧸ P := fun i => L.flag (v, i)
def FlaggedLocalSystem.edgeFlags {P : Subgroup G} {s : Subgroup.center G}
    (L : FlaggedLocalSystem G Γ P s)
    (h : Γ.Vertex × Fin 3) : Fin 2 → G ⧸ P := ![L.flag (h.1, h.2 - 1), L.flag h]
def IsPunctureCorners (Γ : TrivalentRibbonGraph) {n : ℕ} (c : Fin n → Γ.Vertex × Fin 3) : Prop :=
  (∀ h, Γ.pair h ≠ h) ∧ ∀ d, ∃! k, ∃ m, Γ.faceSucc^[m] (c k) = d
variable (G Γ) in
def FramedFibreProduct (B : Subgroup G) {n : ℕ}
    (c : {c : Fin n → Γ.Vertex × Fin 3 // Γ.IsPunctureCorners c}) : Type _ :=
  {p : Connection G Γ 1 × (Fin n → GrothendieckResolution G B) //
    ∀ k, (p.2 k).1.1 = p.1.faceMonodromy (c.1 k)}
instance {B : Subgroup G} {n : ℕ} {c : {c : Fin n → Γ.Vertex × Fin 3 // Γ.IsPunctureCorners c}} :
    MulAction (Γ.Vertex → G) (Γ.FramedFibreProduct G B c) where
  smul φ p := ⟨(φ • p.1.1, fun k => φ (c.1 k).1 • p.1.2 k), fun k => by
    have key : ∀ m d, (φ • p.1.1).facePathTransport m d =
        φ (Γ.faceSucc^[m] d).1 * p.1.1.facePathTransport m d * (φ d.1)⁻¹ := by
      intro m; induction m with
      | zero => intro d; simp only [Connection.facePathTransport, Function.iterate_zero_apply,
          mul_one, mul_inv_cancel]
      | succ m ih => intro d; simp only [Connection.facePathTransport, ih,
          Connection.smul_transport, Function.iterate_succ_apply, faceSucc]; group
    show _ * (p.1.2 k).1.1 * _ = (φ • p.1.1).facePathTransport _ (c.1 k)
    rw [key, Function.iterate_minimalPeriod, p.2 k]; rfl⟩
  one_smul p := Subtype.ext <| Prod.ext (one_smul _ _) (funext fun k => one_smul G _)
  mul_smul φ ψ p := Subtype.ext <| Prod.ext (mul_smul _ _ _) (funext fun k => mul_smul _ _ _)
variable (G Γ) in
abbrev FramedStack (B : Subgroup G) {n : ℕ}
    (c : {c : Fin n → Γ.Vertex × Fin 3 // Γ.IsPunctureCorners c}) : Type _ :=
  CategoryTheory.ActionCategory (Γ.Vertex → G) (Γ.FramedFibreProduct G B c)
/-- A map of trivalent ribbon graphs, such as the projection of a covering: a map of half-edges that
respects the cyclic order of the three half-edges at each vertex and the pairing. The numbers
`0, 1, 2` of the half-edges at a vertex only record their cyclic order, so a map may turn them. Inner
edges go to inner edges and legs to legs. As the corner `(v, i)` lies between the half-edges `(v, i)`
and `(v, i + 1)`, `toFun` is the map of corners too.
See more: fock-goncharov-moduli-local-systems, §10.7 (p. 161), the lift of a graph to a cover.
Catalogue: qt-con-embedding-of-x-g-s-into-x-g-s-via-a-double-cover-ramified-at. -/
structure Hom (Γ' Γ : TrivalentRibbonGraph) where
  /-- The map of half-edges. -/ toFun : Γ'.Vertex × Fin 3 → Γ.Vertex × Fin 3
  map_add_one : ∀ h, toFun (h.1, h.2 + 1) = ((toFun h).1, (toFun h).2 + 1)
  map_pair : ∀ h, toFun (Γ'.pair h) = Γ.pair (toFun h)
  map_inner : ∀ h, Γ'.pair h ≠ h → Γ.pair (toFun h) ≠ toFun h
/-- The map of vertices under a map of ribbon graphs. -/
def Hom.vert (f : Hom Γ' Γ) (v : Γ'.Vertex) : Γ.Vertex := (f.toFun (v, 0)).1
def FlaggedLocalSystem.pullback {P : Subgroup G} {s : Subgroup.center G} (f : Hom Γ' Γ)
    (L : FlaggedLocalSystem G Γ P s) : FlaggedLocalSystem G Γ' P s where
  conn := ⟨fun h => L.conn.transport (f.toFun h),
    fun h hh => by rw [f.map_pair]; exact L.conn.transport_pair _ (f.map_inner h hh),
    fun h hh => L.conn.transport_leg _ (by rw [← f.map_pair, hh])⟩
  flag c := L.flag (f.toFun c)
  flag_flat c hc := by
    have h := f.map_inner _ hc
    rw [f.map_add_one] at h
    simpa only [faceSucc, f.map_pair, f.map_add_one] using L.flag_flat _ h
def Hom.pullbackModuli (f : Hom Γ' Γ) (P : Subgroup G) (s : Subgroup.center G) :
    MulAction.orbitRel.Quotient (Γ.Vertex → G) (FlaggedLocalSystem G Γ P s) →
      MulAction.orbitRel.Quotient (Γ'.Vertex → G) (FlaggedLocalSystem G Γ' P s) :=
  Quotient.map' (FlaggedLocalSystem.pullback f) fun _ M ⟨φ, hφ⟩ => ⟨φ ∘ f.vert, by
    have hv (h : Γ'.Vertex × Fin 3) : f.vert h.1 = (f.toFun h).1 := by
      obtain ⟨v, i⟩ := h
      have h1 := congrArg Prod.fst (f.map_add_one (v, 0))
      have h2 := congrArg Prod.fst (f.map_add_one (v, 1))
      fin_cases i
      exacts [rfl, h1.symm, (h2.trans h1).symm]
    subst hφ
    refine FlaggedLocalSystem.ext (Connection.ext (funext fun h => ?_)) (funext fun c => ?_)
    · show φ (f.vert (Γ'.pair h).1) * _ * (φ (f.vert h.1))⁻¹ =
        φ (Γ.pair (f.toFun h)).1 * _ * (φ (f.toFun h).1)⁻¹
      rw [hv, hv, f.map_pair]; rfl
    · show φ (f.vert c.1) • _ = φ (f.toFun c).1 • _
      rw [hv]; rfl⟩
/-- The face path through the corner `c` meets no leg: it runs around a puncture of the surface. -/
def IsPunctureFace (Γ : TrivalentRibbonGraph) (c : Γ.Vertex × Fin 3) : Prop :=
  ∀ m, Γ.pair ((Γ.faceSucc^[m] c).1, (Γ.faceSucc^[m] c).2 + 1) ≠
    ((Γ.faceSucc^[m] c).1, (Γ.faceSucc^[m] c).2 + 1)
/-- The map `f` of ribbon graphs ramifies at the puncture of the corner `c`: some face path over the
one through `c` is longer. -/
def _root_.ComplementaryLemmas.IsRamifiedAt (f : Hom Γ' Γ) (c : Γ.Vertex × Fin 3) : Prop :=
  Γ.IsPunctureFace c ∧ ∃ c', f.toFun c' = c ∧
    Function.minimalPeriod Γ'.faceSucc c' ≠ Function.minimalPeriod Γ.faceSucc c
open ComplementaryLemmas in
/-- The lift of a (connected) graph `Γ` on a surface `S` to a 2:1 cover of `S` that is ramified at
the puncture of the corner `branch`: the face path around it is twice as long on the cover.

The source asks that this be the only ramification point. That is asked here if `Γ` has a leg, so
that some hole of `S` has marked points on its boundary. If `Γ` has no leg, all holes of `S` are
punctures, a 2:1 cover ramifies at an even number of them, and none is as the source wants it; here
the cover may then ramify at one more puncture. The source takes for `branch` the centre of an eye;
here it is any puncture.
See more: fock-goncharov-moduli-local-systems, §10.7 (p. 161).
Catalogue: qt-con-embedding-of-x-g-s-into-x-g-s-via-a-double-cover-ramified-at.
Convention: if `Γ` has a leg, `branch` is the only ramification point. Without legs all holes are punctures, a 2:1 cover ramifies at an even number of them, so the cover of the source does not exist, and one more puncture may ramify here. `branch` is any puncture, not only the centre of an eye. -/
structure DoubleCover (Γ : TrivalentRibbonGraph) where
  /-- The graph on the cover. -/ cover : TrivalentRibbonGraph
  /-- The projection. -/ proj : Hom cover Γ
  /-- The involution of the cover. -/ deck : Hom cover cover
  deck_ne : ∀ h, deck.toFun h ≠ h
  proj_deck : ∀ h, proj.toFun (deck.toFun h) = proj.toFun h
  fibre : ∀ h k, proj.toFun h = proj.toFun k → k = h ∨ k = deck.toFun h
  proj_surjective : Function.Surjective proj.toFun
  /-- A corner at the ramification point. -/ branch : Γ.Vertex × Fin 3
  branch_puncture : Γ.IsPunctureFace branch
  ramified : ∀ c, proj.toFun c = branch → Function.minimalPeriod cover.faceSucc c =
    2 * Function.minimalPeriod Γ.faceSucc branch
  /-- No other puncture is ramified if `Γ` has a leg, and at most one other if `Γ` has none. -/
  unramified : ∀ c d, IsRamifiedAt proj c → IsRamifiedAt proj d →
    (∀ m, Γ.faceSucc^[m] branch ≠ c) → (∀ m, Γ.faceSucc^[m] branch ≠ d) →
      (∀ h, Γ.pair h ≠ h) ∧ ∃ m, Γ.faceSucc^[m] c = d
def DoubleCover.embedding (π : DoubleCover Γ) (B : Subgroup G) :
    Γ.FramedModuli G B → π.cover.FramedModuli G B := π.proj.pullbackModuli B 1
def DoubleCover.involution (π : DoubleCover Γ) (B : Subgroup G) :
    π.cover.FramedModuli G B → π.cover.FramedModuli G B := π.deck.pullbackModuli B 1

end TrivalentRibbonGraph
