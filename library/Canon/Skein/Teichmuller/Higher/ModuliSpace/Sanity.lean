import Canon.Skein.Teichmuller.Higher.ModuliSpace
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

noncomputable section

namespace ModuliSpaceSanity

open TrivalentRibbonGraph HigherTeichmuller

variable {G : Type*} [Group G]

/-- The tripod: one vertex and three legs (the ribbon graph dual to a triangle). -/
def tripod : TrivalentRibbonGraph where
  Vertex := Unit
  pair := id
  pair_involutive _ := rfl

/-- The empty ribbon graph. -/
def emptyGraph : TrivalentRibbonGraph where
  Vertex := Empty
  pair := id
  pair_involutive _ := rfl

/-- The flagged local system on the tripod with flags `F i` at its corners (transport is `1`; the
tripod has no inner edge, so any twist `s` is allowed). -/
def tripodSystem (P : Subgroup G) (s : Subgroup.center G) (F : Fin 3 → G ⧸ P) :
    FlaggedLocalSystem G tripod P s where
  conn := ⟨fun _ => 1, fun _ hh => (hh rfl).elim, fun _ _ => rfl⟩
  flag c := F c.2
  flag_flat _ hc := (hc rfl).elim

/-- Gauge classes of flagged local systems on the tripod are flag triples modulo `G`. -/
theorem tripodSystem_mk_eq_iff (P : Subgroup G) (s : Subgroup.center G) (F F' : Fin 3 → G ⧸ P) :
    (Quotient.mk'' (tripodSystem P s F) :
        MulAction.orbitRel.Quotient (tripod.Vertex → G) (FlaggedLocalSystem G tripod P s)) =
      Quotient.mk'' (tripodSystem P s F') ↔ ∃ g : G, ∀ i, g • F i = F' i := by
  constructor
  · intro h
    obtain ⟨φ, hφ⟩ := Quotient.exact' h
    refine ⟨(φ ())⁻¹, fun i => ?_⟩
    have h1 : φ () • F' i = F i := congrFun (congrArg FlaggedLocalSystem.flag hφ) ((), i)
    rw [← h1, inv_smul_smul]
  · rintro ⟨g, hg⟩
    refine Quotient.sound' ⟨fun _ => g⁻¹, FlaggedLocalSystem.ext
      (Connection.ext (funext fun h => ?_)) (funext fun c => ?_)⟩
    · show g⁻¹ * 1 * g⁻¹⁻¹ = 1
      group
    · show g⁻¹ • F' c.2 = F c.2
      rw [← hg, inv_smul_smul]

/-- `X_{G,t} = Conf₃(G ⧸ B)` for the tripod `t`: two flag triples give the same point of the
moduli space iff a single `g ∈ G` carries one to the other.
Catalogue: qt-def-moduli-spaces-x-g-and-a-g-of-framed-decorated-unipotent-g-lo. -/
theorem tripod_framedModuli_mk_eq_iff (P : Subgroup G) (F F' : Fin 3 → G ⧸ P) :
    (Quotient.mk'' (tripodSystem P 1 F) : tripod.FramedModuli G P) =
      Quotient.mk'' (tripodSystem P 1 F') ↔ ∃ g : G, ∀ i, g • F i = F' i :=
  tripodSystem_mk_eq_iff P 1 F F'

/-- `A_{G,t} = Conf₃(G ⧸ U)` for the tripod, for every twist `s`: decorations modulo `G`.
Catalogue: qt-def-moduli-spaces-x-g-and-a-g-of-framed-decorated-unipotent-g-lo. -/
theorem tripod_decoratedModuli_mk_eq_iff (U : Subgroup G) (s : Subgroup.center G)
    (F F' : Fin 3 → G ⧸ U) :
    (Quotient.mk'' (tripodSystem U s F) : tripod.DecoratedModuli G U s) =
      Quotient.mk'' (tripodSystem U s F') ↔ ∃ g : G, ∀ i, g • F i = F' i :=
  tripodSystem_mk_eq_iff U s F F'

/-- The empty graph carries at most one framed local system up to gauge.
Catalogue: qt-def-moduli-spaces-x-g-and-a-g-of-framed-decorated-unipotent-g-lo. -/
theorem emptyGraph_framedModuli_subsingleton (B : Subgroup G) :
    Subsingleton (emptyGraph.FramedModuli G B) :=
  ⟨fun x y => Quotient.inductionOn₂' x y fun _ _ => congrArg Quotient.mk''
    (FlaggedLocalSystem.ext (Connection.ext (funext fun h => Empty.elim h.1))
      (funext fun c => Empty.elim c.1))⟩

/-- On a ribbon graph without legs, transport along `n` face steps carries the flag at a corner
to the flag at the corner `n` steps later. -/
theorem facePathTransport_smul_flag {Γ : TrivalentRibbonGraph} {P : Subgroup G}
    {s : Subgroup.center G} (hΓ : ∀ h, Γ.pair h ≠ h) (L : FlaggedLocalSystem G Γ P s) :
    ∀ n d, L.conn.facePathTransport n d • L.flag d = L.flag (Γ.faceSucc^[n] d) := by
  intro n
  induction n with
  | zero => intro d; simp [Connection.facePathTransport]
  | succ n ih =>
    intro d
    rw [Connection.facePathTransport, mul_smul, ← L.flag_flat d (hΓ _), ih,
      Function.iterate_succ_apply]

/-- On a ribbon graph without legs, the `i`-th affine flag at `v` is invariant under the monodromy
`M_{v,α}` around the face `α` through the corner `(v, i)`.
Catalogue: qt-con-monodromy-invariant-affine-flags-at-a-vertex-of-a-decorated. -/
theorem faceMonodromy_smul_vertexFlags {Γ : TrivalentRibbonGraph} {P : Subgroup G}
    {s : Subgroup.center G} (hΓ : ∀ h, Γ.pair h ≠ h) (L : FlaggedLocalSystem G Γ P s)
    (v : Γ.Vertex) (i : Fin 3) :
    L.conn.faceMonodromy (v, i) • L.vertexFlags v i = L.vertexFlags v i := by
  show L.conn.facePathTransport _ (v, i) • L.flag (v, i) = L.flag (v, i)
  rw [facePathTransport_smul_flag hΓ, Function.iterate_minimalPeriod]

/-- At the vertex of the tripod the three affine flags are the configuration's flags, in order.
Catalogue: qt-con-monodromy-invariant-affine-flags-at-a-vertex-of-a-decorated. -/
theorem tripodSystem_vertexFlags (P : Subgroup G) (s : Subgroup.center G) (F : Fin 3 → G ⧸ P) :
    (tripodSystem P s F).vertexFlags () = F := rfl

/-- Along an inner half-edge `h`, transport carries the first edge flag at `h` to the second edge
flag at the reversed half-edge: both are the flat section of the same face.
Catalogue: qt-con-monodromy-invariant-affine-flags-at-an-edge-of-a-decorated-l. -/
theorem transport_smul_edgeFlags {Γ : TrivalentRibbonGraph} {P : Subgroup G}
    {s : Subgroup.center G} (L : FlaggedLocalSystem G Γ P s) (h : Γ.Vertex × Fin 3)
    (hh : Γ.pair h ≠ h) :
    L.conn.transport h • L.edgeFlags h 0 = L.edgeFlags (Γ.pair h) 1 := by
  have h1 := L.flag_flat (h.1, h.2 - 1) (by simpa using hh)
  simp only [faceSucc, sub_add_cancel, Prod.mk.eta] at h1
  simpa [FlaggedLocalSystem.edgeFlags] using h1.symm

/-- On a ribbon graph without legs, the two edge flags are invariant under the monodromies of
the two faces sharing the edge.
Catalogue: qt-con-monodromy-invariant-affine-flags-at-an-edge-of-a-decorated-l. -/
theorem faceMonodromy_smul_edgeFlags {Γ : TrivalentRibbonGraph} {P : Subgroup G}
    {s : Subgroup.center G} (hΓ : ∀ h, Γ.pair h ≠ h) (L : FlaggedLocalSystem G Γ P s)
    (h : Γ.Vertex × Fin 3) :
    L.conn.faceMonodromy (h.1, h.2 - 1) • L.edgeFlags h 0 = L.edgeFlags h 0 ∧
      L.conn.faceMonodromy h • L.edgeFlags h 1 = L.edgeFlags h 1 :=
  ⟨faceMonodromy_smul_vertexFlags hΓ L h.1 (h.2 - 1), faceMonodromy_smul_vertexFlags hΓ L h.1 h.2⟩

variable {U B : Subgroup G}

/-- FG's defining property of `g_a` (`U ⊓ B = ⊥`): if `g` sends `p` to the standard pair, it
sends `q` to `g_a` applied to the standard pair.
Catalogue: qt-con-the-elements-g-a-attached-to-oriented-edges-of-the-hexagons. -/
theorem smul_eq_hexagonEdgeElement_smul (hfree : U ⊓ B = ⊥) {p q : (G ⧸ U) × (G ⧸ B)}
    (hp : p ∈ MulAction.orbit G (((1 : G) : G ⧸ U), ((1 : G) : G ⧸ B)))
    (hq : q ∈ MulAction.orbit G (((1 : G) : G ⧸ U), ((1 : G) : G ⧸ B)))
    (g : G) (hg : g • p = (((1 : G) : G ⧸ U), ((1 : G) : G ⧸ B))) :
    g • q = hexagonEdgeElement hp hq • (((1 : G) : G ⧸ U), ((1 : G) : G ⧸ B)) := by
  have hxp := (MulAction.mem_orbit_iff.mp hp).choose_spec
  have hxq := (MulAction.mem_orbit_iff.mp hq).choose_spec
  set x := (MulAction.mem_orbit_iff.mp hp).choose
  have h1 : (g * x) • (((1 : G) : G ⧸ U), ((1 : G) : G ⧸ B)) =
      (((1 : G) : G ⧸ U), ((1 : G) : G ⧸ B)) := by rw [mul_smul, hxp, hg]
  simp only [Prod.smul_mk, Prod.mk.injEq, MulAction.Quotient.smul_coe, smul_eq_mul,
    mul_one] at h1
  have hU : (g * x)⁻¹ * 1 ∈ U := QuotientGroup.eq.mp h1.1
  have hB : (g * x)⁻¹ * 1 ∈ B := QuotientGroup.eq.mp h1.2
  have h2 : (g * x)⁻¹ * 1 ∈ U ⊓ B := ⟨hU, hB⟩
  rw [hfree, Subgroup.mem_bot, mul_one, inv_eq_one] at h2
  rw [hexagonEdgeElement, mul_smul, hxq, eq_inv_of_mul_eq_one_left h2]

/-- Property i): reversing the orientation of the edge replaces `g_a` by its inverse.
Catalogue: qt-con-the-elements-g-a-attached-to-oriented-edges-of-the-hexagons. -/
theorem hexagonEdgeElement_symm {p q : (G ⧸ U) × (G ⧸ B)}
    (hp : p ∈ MulAction.orbit G (((1 : G) : G ⧸ U), ((1 : G) : G ⧸ B)))
    (hq : q ∈ MulAction.orbit G (((1 : G) : G ⧸ U), ((1 : G) : G ⧸ B))) :
    hexagonEdgeElement hq hp = (hexagonEdgeElement hp hq)⁻¹ := by
  simp [hexagonEdgeElement]

/-- Property ii) for a triangle of pairs: the product of the `g_a` around a closed loop is `1`.
Catalogue: qt-con-the-elements-g-a-attached-to-oriented-edges-of-the-hexagons. -/
theorem hexagonEdgeElement_loop {p q r : (G ⧸ U) × (G ⧸ B)}
    (hp : p ∈ MulAction.orbit G (((1 : G) : G ⧸ U), ((1 : G) : G ⧸ B)))
    (hq : q ∈ MulAction.orbit G (((1 : G) : G ⧸ U), ((1 : G) : G ⧸ B)))
    (hr : r ∈ MulAction.orbit G (((1 : G) : G ⧸ U), ((1 : G) : G ⧸ B))) :
    hexagonEdgeElement hp hq * hexagonEdgeElement hq hr * hexagonEdgeElement hr hp = 1 := by
  simp only [hexagonEdgeElement]
  group

section Pinned

variable {K : Type*} [Field K] {I : Type*} {M : CoxeterMatrix I} {W : Type*} [Group W] [Finite W]
  {Γ : TrivalentRibbonGraph} {s : Subgroup.center G}

/-- The oriented hexagon edge `(i, j) → (i', j')`. -/
def hexEdge (i j i' j' : Fin 3)
    (h : i ≠ j ∧ i' ≠ j' ∧ ((i' = j ∧ j' = i) ∨ (i' = i ∧ j' ≠ j)) := by decide) :
    HexagonEdge :=
  ⟨(⟨(i, j), h.1⟩, ⟨(i', j'), h.2.1⟩), h.2.2⟩

/-- The oriented hexagon edge with the opposite orientation. -/
def hexEdgeReverse (e : HexagonEdge) : HexagonEdge :=
  ⟨(e.1.2, e.1.1), by
    rcases e with ⟨⟨a, b⟩, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    exacts [Or.inl ⟨h2.symm, h1.symm⟩, Or.inr ⟨h1.symm, Ne.symm h2⟩]⟩

/-- The frame of a pair is unique when the standard pair has trivial stabiliser. -/
theorem choose_eq_of_smul_eq {α : Type*} [MulAction G α] {o q : α}
    (hstab : ∀ g : G, g • o = o → g = 1) (hq : ∃ m : G, m • o = q) (y : G) (hy : y • o = q) :
    hq.choose = y := by
  have h1 := hstab (y⁻¹ * hq.choose) (by rw [mul_smul, hq.choose_spec, ← hy, inv_smul_smul])
  exact (inv_mul_eq_one.mp h1).symm

/-- The map from affine flags to flags `G ⧸ U → G ⧸ B` is `G`-equivariant. -/
theorem quotientMapOfLE_smul {U B : Subgroup G} (hUB : U ≤ B) (g : G) (a : G ⧸ U) :
    Subgroup.quotientMapOfLE hUB (g • a) = g • Subgroup.quotientMapOfLE hUB a := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
  rfl

/-- A central element of `B` acts trivially on `G ⧸ B`. -/
theorem center_smul_eq {B : Subgroup G} (s : Subgroup.center G) (hs : (s : G) ∈ B)
    (b : G ⧸ B) : (s : G) • b = b := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective b
  rw [MulAction.Quotient.smul_mk, QuotientGroup.eq]
  have e : ((s : G) * x)⁻¹ * x = (s : G)⁻¹ := by
    rw [← Subgroup.mem_center_iff.mp s.2 x]
    group
  rw [smul_eq_mul, e]
  exact B.inv_mem hs

end Pinned

/-- `G̃ = {(g, xB) | x⁻¹ g x ∈ B}`: the pair `(g, xB)` lies on Grothendieck's resolution iff
`g` lies in the Borel subgroup of the flag `xB`.
Catalogue: qt-con-the-moduli-stack-x-g-s-as-a-cartesian-square-over-h-n-and-h. -/
theorem exists_grothendieckResolution_iff (B : Subgroup G) (g x : G) :
    (∃ r : GrothendieckResolution G B, r.1 = (g, (x : G ⧸ B))) ↔ x⁻¹ * g * x ∈ B := by
  have key : g • (x : G ⧸ B) = x ↔ x⁻¹ * g * x ∈ B := by
    rw [MulAction.Quotient.smul_coe, smul_eq_mul, QuotientGroup.eq, ← B.inv_mem_iff]
    simp [mul_assoc]
  constructor
  · rintro ⟨r, hr⟩
    have h := r.2
    rw [hr] at h
    exact key.mp h
  · exact fun h => ⟨⟨(g, x), key.mpr h⟩, rfl⟩

/-- The theta graph `θ`: two vertices, the half-edges `(0, i)` and `(1, i)` paired (no legs; dual
to the two-triangle triangulation of the once-punctured torus). -/
def theta : TrivalentRibbonGraph where
  Vertex := Fin 2
  pair p := (p.1 + 1, p.2)
  pair_involutive := by unfold Function.Involutive; decide

/-- With no chosen corner there is no choice of one edge per puncture: the fibre product is over
the punctures, so `n = 0` does not give the unframed `L_{G,S}`.
Catalogue: qt-con-the-moduli-stack-x-g-s-as-a-cartesian-square-over-h-n-and-h. -/
theorem not_isPunctureCorners_zero {Γ : TrivalentRibbonGraph} (v : Γ.Vertex) :
    ¬ Γ.IsPunctureCorners (Fin.elim0 : Fin 0 → Γ.Vertex × Fin 3) := fun h =>
  (h.2 (v, 0)).exists.elim fun k _ => k.elim0

/-- The single corner `(0, 0)` of `θ` picks one edge for the one puncture of the torus.
Catalogue: qt-con-the-moduli-stack-x-g-s-as-a-cartesian-square-over-h-n-and-h. -/
theorem theta_isPunctureCorners :
    theta.IsPunctureCorners (fun _ : Fin 1 => ((0 : Fin 2), (0 : Fin 3))) := by
  refine ⟨by unfold theta; decide, fun d => ⟨0, ?_, fun k _ => Subsingleton.elim k 0⟩⟩
  obtain ⟨v, i⟩ := d
  fin_cases v <;> fin_cases i
  exacts [⟨0, rfl⟩, ⟨4, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨1, rfl⟩, ⟨5, rfl⟩]

/-- Every framed local system on `Γ` gives a point of `X'_{G,S}`: its flag at each chosen corner
is fixed by the face monodromy there.
Catalogue: qt-con-the-moduli-stack-x-g-s-as-a-cartesian-square-over-h-n-and-h. -/
theorem exists_framedFibreProduct {Γ : TrivalentRibbonGraph} (B : Subgroup G) {n : ℕ}
    (c : {c : Fin n → Γ.Vertex × Fin 3 // Γ.IsPunctureCorners c})
    (L : FlaggedLocalSystem G Γ B 1) :
    ∃ p : Γ.FramedFibreProduct G B c, p.1.1 = L.conn ∧ ∀ k, (p.1.2 k).1.2 = L.flag (c.1 k) :=
  ⟨⟨(L.conn, fun k => ⟨(L.conn.faceMonodromy (c.1 k), L.flag (c.1 k)),
    faceMonodromy_smul_vertexFlags c.2.1 L (c.1 k).1 (c.1 k).2⟩), fun _ => rfl⟩,
    rfl, fun _ => rfl⟩

/-- The monogon: one vertex, a loop joining the half-edges `0` and `1`, a leg at `2` (dual to the
once-punctured monogon, FG's self-folded ⸢eye⸣). Its faces: the puncture through the corner
`0`, and the boundary through the corners `1`, `2`. -/
def monogon : TrivalentRibbonGraph where
  Vertex := Unit
  pair h := (h.1, ![1, 0, 2] h.2)
  pair_involutive := by unfold Function.Involutive; decide

/-- The double cover of the monogon: two sheets, exchanged along the loop. -/
def monogonCover : TrivalentRibbonGraph where
  Vertex := Fin 2
  pair h := (if h.2 = 2 then h.1 else h.1 + 1, ![1, 0, 2] h.2)
  pair_involutive := by unfold Function.Involutive; decide

/-- The monogon with its half-edges numbered from another one: the loop joins `1` and `2`, the leg
is at `0`. -/
def turnedMonogon : TrivalentRibbonGraph where
  Vertex := Unit
  pair h := (h.1, ![0, 2, 1] h.2)
  pair_involutive := by unfold Function.Involutive; decide

/-- The numbers of the half-edges at a vertex only record their cyclic order: the monogon maps to
the monogon numbered from another half-edge, and back. Catches maps that must keep the numbers.
Catalogue: qt-con-embedding-of-x-g-s-into-x-g-s-via-a-double-cover-ramified-at. -/
theorem nonempty_hom_turnedMonogon :
    Nonempty (Hom monogon turnedMonogon) ∧ Nonempty (Hom turnedMonogon monogon) :=
  ⟨⟨fun h => (h.1, h.2 + 1), fun _ => rfl, by unfold monogon turnedMonogon; decide,
    by unfold monogon turnedMonogon; decide⟩,
    ⟨fun h => (h.1, h.2 + 2), fun h => Prod.ext rfl (add_right_comm _ _ _),
      by unfold monogon turnedMonogon; decide, by unfold monogon turnedMonogon; decide⟩⟩

/-- The plane theta graph: the half-edges `(0, i)` and `(1, -i)` are paired, so that the three
edges leave the two vertices in opposite cyclic orders. It has three faces, each through two
corners: a graph on the sphere with three punctures, each of them the centre of an eye. -/
def planeTheta : TrivalentRibbonGraph where
  Vertex := Fin 2
  pair p := (p.1 + 1, -p.2)
  pair_involutive := by unfold Function.Involutive; decide

/-- A map of ribbon graphs commutes with the face step. -/
theorem toFun_faceSucc {Γ' Γ : TrivalentRibbonGraph} (f : Hom Γ' Γ) (c : Γ'.Vertex × Fin 3) :
    f.toFun (Γ'.faceSucc c) = Γ.faceSucc (f.toFun c) := by
  rw [faceSucc, f.map_pair, f.map_add_one, faceSucc]

/-- Maps of ribbon graphs keep the cyclic orders: there is none from the theta graph on the torus,
which has one face, to the one on the sphere, which has three, nor back. Catches maps that ignore
the cyclic orders.
Catalogue: qt-con-embedding-of-x-g-s-into-x-g-s-via-a-double-cover-ramified-at. -/
theorem isEmpty_hom_theta_planeTheta :
    IsEmpty (Hom theta planeTheta) ∧ IsEmpty (Hom planeTheta theta) := by
  have h1 : ∀ c, planeTheta.faceSucc (planeTheta.faceSucc c) = c := by unfold planeTheta; decide
  have h2 : ∀ c, theta.faceSucc (theta.faceSucc c) ≠ c := by unfold theta; decide
  have h3 : ∀ c, theta.faceSucc (theta.faceSucc c) = (c.1, c.2 + 1 + 1) := by unfold theta; decide
  refine ⟨⟨fun f => ?_⟩, ⟨fun f => ?_⟩⟩
  · let c : theta.Vertex × Fin 3 := ((0 : Fin 2), 0)
    have h : f.toFun (theta.faceSucc (theta.faceSucc c)) = f.toFun c := by
      rw [toFun_faceSucc, toFun_faceSucc, h1]
    rw [h3, f.map_add_one (c.1, c.2 + 1), f.map_add_one c] at h
    exact (by decide : ∀ i : Fin 3, i + 1 + 1 ≠ i) _ (congrArg Prod.snd h)
  · let c : planeTheta.Vertex × Fin 3 := ((0 : Fin 2), 0)
    have h : f.toFun (planeTheta.faceSucc (planeTheta.faceSucc c)) =
        theta.faceSucc (theta.faceSucc (f.toFun c)) := by rw [toFun_faceSucc, toFun_faceSucc]
    rw [h1] at h
    exact h2 _ h.symm

/-- The minimal period of a point that returns after `n` steps and not before. -/
theorem minimalPeriod_eq {α : Type*} {f : α → α} {x : α} {n : ℕ} (hn : 0 < n) (h : f^[n] x = x)
    (h' : ∀ k < n, 0 < k → f^[k] x ≠ x) : Function.minimalPeriod f x = n := by
  have hp : Function.IsPeriodicPt f n x := h
  refine (hp.minimalPeriod_le hn).antisymm (not_lt.1 fun hlt => ?_)
  exact h' _ hlt (hp.minimalPeriod_pos hn) Function.iterate_minimalPeriod

/-- The double cover of the monogon ramified at its puncture (the lift of the length-1 face is a
single face of length 2), with the sheet swap as deck involution. -/
def monogonDoubleCover : DoubleCover monogon where
  cover := monogonCover
  proj := ⟨fun h => ((), h.2), fun _ => rfl, fun _ => rfl, by unfold monogon monogonCover; decide⟩
  deck := ⟨(fun h => (h.1 + 1, h.2) : Fin 2 × Fin 3 → Fin 2 × Fin 3), fun _ => rfl,
    by unfold monogonCover; decide,
    by unfold monogonCover; decide⟩
  deck_ne := by unfold monogonCover; decide
  proj_deck _ := rfl
  fibre := by unfold monogon monogonCover; decide
  proj_surjective h := ⟨((0 : Fin 2), h.2), rfl⟩
  branch := ((), 0)
  branch_puncture m := by
    rw [Function.iterate_fixed (rfl : monogon.faceSucc ((), 0) = ((), 0))]
    unfold monogon; decide
  ramified := by
    rintro ⟨v, i⟩ h
    obtain rfl : i = 0 := congrArg Prod.snd h
    rw [minimalPeriod_eq one_pos (show monogon.faceSucc^[1] ((), 0) = ((), 0) from rfl)
      fun _ h1 h0 => absurd h1 (not_lt.2 h0)]
    exact minimalPeriod_eq two_pos
      ((by unfold monogonCover; decide :
        ∀ v : monogonCover.Vertex, monogonCover.faceSucc^[2] (v, 0) = (v, 0)) v)
      ((by unfold monogonCover; decide : ∀ v : monogonCover.Vertex, ∀ k < 2, 0 < k →
        monogonCover.faceSucc^[k] (v, 0) ≠ (v, 0)) v)
  unramified := by
    rintro ⟨⟨⟩, i⟩ d hc - hne -
    fin_cases i
    exacts [(hne 0 rfl).elim, (hc.1 0 rfl).elim, (hc.1 1 rfl).elim]

/-- Double covers in the sense of the definition exist (the ramified cover of the monogon).
Catalogue: qt-con-embedding-of-x-g-s-into-x-g-s-via-a-double-cover-ramified-at. -/
theorem doubleCover_monogon_nonempty : Nonempty (DoubleCover monogon) := ⟨monogonDoubleCover⟩

/-- The deck transformation of a double cover is an involution. -/
theorem deck_deck {Γ : TrivalentRibbonGraph} (π : DoubleCover Γ) (h : π.cover.Vertex × Fin 3) :
    π.deck.toFun (π.deck.toFun h) = h :=
  (π.fibre h _ (by rw [π.proj_deck, π.proj_deck])).resolve_right (π.deck_ne _)

/-- A double cover has two sheets over each half-edge. -/
theorem exists_ne_proj_eq {Γ : TrivalentRibbonGraph} (π : DoubleCover Γ)
    (h : π.cover.Vertex × Fin 3) : ∃ k, k ≠ h ∧ π.proj.toFun k = π.proj.toFun h :=
  ⟨_, π.deck_ne h, π.proj_deck h⟩

/-- A corner next to a leg lies at no puncture. -/
theorem not_isPunctureFace_tripod (c : tripod.Vertex × Fin 3) : ¬tripod.IsPunctureFace c :=
  fun h => h 0 rfl

/-- The double cover of the plane theta graph with the sheets exchanged along the edge of `(0, 0)`:
a graph on the sphere with four punctures. -/
def planeThetaCover : TrivalentRibbonGraph where
  Vertex := Fin 2 × Fin 2
  pair h := ((h.1.1 + 1, h.1.2 + if h.2 = 0 then 1 else 0), -h.2)
  pair_involutive := by unfold Function.Involutive; decide

/-- The faces of the plane theta graph pass through two corners each. -/
theorem planeTheta_minimalPeriod (c : planeTheta.Vertex × Fin 3) :
    Function.minimalPeriod planeTheta.faceSucc c = 2 :=
  minimalPeriod_eq two_pos
    ((by unfold planeTheta; decide : ∀ c, planeTheta.faceSucc^[2] c = c) c)
    ((by unfold planeTheta; decide : ∀ c, ∀ k < 2, 0 < k → planeTheta.faceSucc^[k] c ≠ c) c)

/-- On the cover of the plane theta graph, the faces over that of the corner `(0, 1)` pass through
two corners, the others through four. -/
theorem planeThetaCover_minimalPeriod (c : planeThetaCover.Vertex × Fin 3) :
    Function.minimalPeriod planeThetaCover.faceSucc c = if c.2 = 1 then 2 else 4 :=
  minimalPeriod_eq (by split_ifs <;> norm_num)
    ((by unfold planeThetaCover; decide :
      ∀ c, planeThetaCover.faceSucc^[if c.2 = 1 then 2 else 4] c = c) c)
    ((by unfold planeThetaCover; decide :
      ∀ c, ∀ k < if c.2 = 1 then 2 else 4, 0 < k → planeThetaCover.faceSucc^[k] c ≠ c) c)

/-- The 2:1 cover of the sphere with three punctures, ramified at two of them. -/
def planeThetaDoubleCover : DoubleCover planeTheta where
  cover := planeThetaCover
  proj := ⟨fun h => (h.1.1, h.2), fun _ => rfl, fun _ => rfl,
    by unfold planeTheta planeThetaCover; decide⟩
  deck := ⟨fun h => ((h.1.1, h.1.2 + 1), h.2), fun _ => rfl, by unfold planeThetaCover; decide,
    by unfold planeThetaCover; decide⟩
  deck_ne := by unfold planeThetaCover; decide
  proj_deck _ := rfl
  fibre := by unfold planeThetaCover; decide
  proj_surjective h := ⟨((h.1, (0 : Fin 2)), h.2), rfl⟩
  branch := ((0 : Fin 2), 0)
  branch_puncture m := by
    generalize planeTheta.faceSucc^[m] ((0 : Fin 2), 0) = c
    revert c
    unfold planeTheta
    decide
  ramified c hc := by
    have h2 : c.2 = 0 := congrArg Prod.snd hc
    rw [planeThetaCover_minimalPeriod, planeTheta_minimalPeriod, h2, if_neg (by decide)]
  unramified := by
    rintro _ _ ⟨-, c, rfl, hc⟩ ⟨-, d, rfl, hd⟩ hb hb'
    rw [planeThetaCover_minimalPeriod, planeTheta_minimalPeriod] at hc hd
    refine ⟨by unfold planeTheta; decide, ?_⟩
    obtain ⟨m, -, hm⟩ := (by unfold planeTheta; decide : ∀ x y : planeTheta.Vertex × Fin 3,
      x.2 ≠ 1 → y.2 ≠ 1 → planeTheta.faceSucc^[0] ((0 : Fin 2), 0) ≠ x →
      planeTheta.faceSucc^[1] ((0 : Fin 2), 0) ≠ x → planeTheta.faceSucc^[0] ((0 : Fin 2), 0) ≠ y →
      planeTheta.faceSucc^[1] ((0 : Fin 2), 0) ≠ y → ∃ m < 2, planeTheta.faceSucc^[m] x = y)
      _ _ (fun h => hc (if_pos h)) (fun h => hd (if_pos h)) (hb 0) (hb 1) (hb' 0) (hb' 1)
    exact ⟨m, hm⟩

/-- On the sphere with three punctures, all of whose holes are punctures, there is a double cover in
the sense of the definition; it ramifies at two of them. Catches a definition that asks for a single
ramification point on such a surface, where no 2:1 cover has one.
Catalogue: qt-con-embedding-of-x-g-s-into-x-g-s-via-a-double-cover-ramified-at. -/
theorem doubleCover_planeTheta_nonempty : Nonempty (DoubleCover planeTheta) :=
  ⟨planeThetaDoubleCover⟩

/-- The face step is injective. -/
theorem faceSucc_injective (Γ : TrivalentRibbonGraph) : Function.Injective Γ.faceSucc := by
  intro c d h
  have e := Prod.mk.inj (Γ.pair_involutive.injective h)
  exact Prod.ext e.1 (add_right_cancel e.2)

/-- On a graph with a leg the source's condition is given back: the cover ramifies at the puncture
of `branch` and at no other one.
Catalogue: qt-con-embedding-of-x-g-s-into-x-g-s-via-a-double-cover-ramified-at. -/
theorem isRamifiedAt_iff_of_leg {Γ : TrivalentRibbonGraph} (π : DoubleCover Γ)
    {h : Γ.Vertex × Fin 3} (hh : Γ.pair h = h) (c : Γ.Vertex × Fin 3) :
    ComplementaryLemmas.IsRamifiedAt π.proj c ↔ ∃ m, Γ.faceSucc^[m] π.branch = c := by
  constructor
  · intro hc
    by_contra hne
    rw [not_exists] at hne
    exact (π.unramified c c hc hc hne hne).1 h hh
  · rintro ⟨m, rfl⟩
    obtain ⟨b, hb⟩ := π.proj_surjective π.branch
    have hper := (faceSucc_injective Γ).mem_periodicPts π.branch
    refine ⟨fun k => ?_, π.cover.faceSucc^[m] b, ?_, ?_⟩
    · rw [← Function.iterate_add_apply]
      exact π.branch_puncture (k + m)
    · rw [← hb]
      exact (Function.Semiconj.iterate_right (f := π.proj.toFun) (toFun_faceSucc π.proj) m) b
    · rw [Function.minimalPeriod_apply_iterate ((faceSucc_injective _).mem_periodicPts b),
        Function.minimalPeriod_apply_iterate hper, π.ramified b hb]
      have := Function.minimalPeriod_pos_of_mem_periodicPts hper
      omega

/-- The image of `i : X_{G,S} → X_{G,S̃}` is fixed by the deck involution `σ`.
Catalogue: qt-con-embedding-of-x-g-s-into-x-g-s-via-a-double-cover-ramified-at. -/
theorem involution_embedding {Γ : TrivalentRibbonGraph} (π : DoubleCover Γ) (B : Subgroup G)
    (x : Γ.FramedModuli G B) : π.involution B (π.embedding B x) = π.embedding B x := by
  refine Quotient.inductionOn' x fun L => ?_
  have e : (L.pullback π.proj).pullback π.deck = L.pullback π.proj :=
    FlaggedLocalSystem.ext (Connection.ext (funext fun h => congrArg L.conn.transport
      (π.proj_deck h))) (funext fun c => congrArg L.flag (π.proj_deck c))
  exact congrArg Quotient.mk'' e

/-- The framed system on the monogon with transport `z` around the loop and every flag `B`
(`z ∈ B`, `z² = 1`). -/
def monogonSystem (B : Subgroup G) (z : G) (hz : z * z = 1) (hzB : z ∈ B) :
    FlaggedLocalSystem G monogon B 1 where
  conn := ⟨fun h => if h.2 = 2 then 1 else z, by
      rintro ⟨⟨⟩, i⟩ hh
      fin_cases i
      exacts [hz, hz, (hh rfl).elim],
    by rintro ⟨⟨⟩, i⟩ hh; fin_cases i <;> first | rfl | exact absurd hh (by decide)⟩
  flag _ := ((1 : G) : G ⧸ B)
  flag_flat c _ := by
    change ((1 : G) : G ⧸ B) = (if (c.2 + 1 : Fin 3) = 2 then (1 : G) else z) • ((1 : G) : G ⧸ B)
    symm
    rw [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one, QuotientGroup.eq, mul_one]
    split_ifs
    · exact B.inv_mem B.one_mem
    · exact B.inv_mem hzB

/-- `i : X_{G,S} → X_{G,S̃}` is not injective on the ramified cover of the monogon when `B` contains
an involution `z` (central, as `-1` in the Borel of `SL₂`, or not, as `diag(-1, 1)` in that of
`PGL₂`): twisting the trivial framed system by `z` around the loop is undone upstairs by the gauge
`z` on one sheet. Injectivity needs the pulled-back framed system to have no gauge automorphism.
Catalogue: qt-con-embedding-of-x-g-s-into-x-g-s-via-a-double-cover-ramified-at. -/
theorem monogonDoubleCover_embedding_not_injective (B : Subgroup G) (z : G)
    (hz : z * z = 1) (hzB : z ∈ B) (hz1 : z ≠ 1) :
    ¬ Function.Injective (monogonDoubleCover.embedding (G := G) B) := by
  intro hinj
  have heq : monogonDoubleCover.embedding B
      (Quotient.mk'' (monogonSystem B 1 (mul_one 1) B.one_mem)) =
        monogonDoubleCover.embedding B (Quotient.mk'' (monogonSystem B z hz hzB)) := by
    apply Quotient.sound'
    refine ⟨(fun v : Fin 2 => if v = 0 then (1 : G) else z), FlaggedLocalSystem.ext
      (Connection.ext (funext fun h => ?_)) (funext fun c => ?_)⟩
    · obtain ⟨(v : Fin 2), i⟩ := h
      have hzz : z⁻¹ = z := inv_eq_of_mul_eq_one_right hz
      change (if (if i = 2 then v else v + 1) = 0 then (1 : G) else z) *
          (if i = 2 then 1 else z) * (if v = 0 then (1 : G) else z)⁻¹ = if i = 2 then 1 else 1
      fin_cases v <;> fin_cases i <;> simp [hzz, hz]
    · obtain ⟨(v : Fin 2), i⟩ := c
      change (if v = 0 then (1 : G) else z) • ((1 : G) : G ⧸ B) = ((1 : G) : G ⧸ B)
      rw [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one, QuotientGroup.eq, mul_one]
      split_ifs
      · exact B.inv_mem B.one_mem
      · exact B.inv_mem hzB
  have key := hinj heq
  · obtain ⟨φ, hφ⟩ := Quotient.exact' key
    apply hz1
    have e := congrArg (fun L : FlaggedLocalSystem G monogon B 1 => L.conn.transport ((), 0)) hφ
    change φ () * (if (0 : Fin 3) = 2 then 1 else z) * (φ ())⁻¹ = if (0 : Fin 3) = 2 then 1 else 1
      at e
    simpa only [show (0 : Fin 3) ≠ 2 by decide, if_false, ite_self, mul_inv_eq_one,
      mul_eq_left] using e

/-- Trivial centre alone does not make `i` injective: the dihedral group `D₃ ≅ S₃` (with `B = G`)
has trivial centre, and `i` is not injective on the ramified cover of the monogon.
Catalogue: qt-con-embedding-of-x-g-s-into-x-g-s-via-a-double-cover-ramified-at. -/
theorem monogonDoubleCover_embedding_not_injective_dihedral :
    Subgroup.center (DihedralGroup 3) = ⊥ ∧
      ¬ Function.Injective (monogonDoubleCover.embedding (G := DihedralGroup 3) ⊤) :=
  ⟨DihedralGroup.center_eq_bot_of_odd_ne_one (by decide) (by decide),
    monogonDoubleCover_embedding_not_injective ⊤ (DihedralGroup.sr 0)
      (DihedralGroup.sr_mul_self 0) trivial (by decide)⟩

namespace Prep

open Matrix

/-- The group `SL₂(ℚ)`. -/
abbrev SL2 : Type := SpecialLinearGroup (Fin 2) ℚ

theorem inv_apply_one_zero (g : SL2) :
    ((g⁻¹ : SL2) : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = -(g : Matrix (Fin 2) (Fin 2) ℚ) 1 0 := by
  simp [SpecialLinearGroup.coe_inv, adjugate_fin_two]

/-- The Borel subgroup of `SL2` of upper triangular matrices (lower-left entry zero): the
stabiliser of the line `⟨e₁⟩`. -/
def borel : Subgroup SL2 where
  carrier := {g | (g : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0}
  mul_mem' {a b} ha hb := by
    change (a : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0 at ha
    change (b : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0 at hb
    change ((a * b : SL2) : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0
    rw [SpecialLinearGroup.coe_mul, mul_apply, Fin.sum_univ_two, ha, hb]
    ring
  one_mem' := by simp
  inv_mem' {g} h := by
    change (g : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0 at h
    change ((g⁻¹ : SL2) : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0
    rw [inv_apply_one_zero, h, neg_zero]

theorem mem_borel_iff (g : SL2) : g ∈ borel ↔ (g : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0 :=
  Iff.rfl

/-- The Weyl element `w = [[0, -1], [1, 0]]`. -/
def wElt : SL2 := ⟨!![0, -1; 1, 0], by simp [det_fin_two]⟩

/-- The diagonal element `diag(q, q⁻¹)`, `q ≠ 0`. -/
def diagElt (q : ℚ) (hq : q ≠ 0) : SL2 := ⟨!![q, 0; 0, q⁻¹], by simp [det_fin_two, hq]⟩

/-- `d = diag(2, 1/2)`. -/
def dElt : SL2 := diagElt 2 two_ne_zero

/-- `e = diag(3, 1/3)`. -/
def eElt : SL2 := diagElt 3 three_ne_zero

theorem smul_mk_eq {g x y : SL2} (h : (g * x)⁻¹ * y ∈ borel) :
    g • (x : SL2 ⧸ borel) = (y : SL2 ⧸ borel) := by
  rw [MulAction.Quotient.smul_coe, smul_eq_mul, QuotientGroup.eq]
  exact h

@[simp] theorem coe_wElt : (wElt : Matrix (Fin 2) (Fin 2) ℚ) = !![0, -1; 1, 0] := rfl

@[simp] theorem coe_diagElt (q : ℚ) (hq : q ≠ 0) :
    (diagElt q hq : Matrix (Fin 2) (Fin 2) ℚ) = !![q, 0; 0, q⁻¹] := rfl

/-- The matrix of an inverse in `SL₂(ℚ)` is the adjugate. -/
theorem coe_inv' (g : SL2) :
    ((g⁻¹ : SL2) : Matrix (Fin 2) (Fin 2) ℚ) = adjugate (g : Matrix (Fin 2) (Fin 2) ℚ) :=
  SpecialLinearGroup.coe_inv g

theorem diagElt_mem_borel (q : ℚ) (hq : q ≠ 0) : diagElt q hq ∈ borel := by
  rw [mem_borel_iff, coe_diagElt]; rfl

theorem wElt_conj_diagElt_mem_borel (q : ℚ) (hq : q ≠ 0) :
    (diagElt q hq * wElt)⁻¹ * wElt ∈ borel := by
  rw [mem_borel_iff]
  simp only [SpecialLinearGroup.coe_mul, coe_inv', coe_wElt, coe_diagElt, adjugate_fin_two,
    mul_fin_two]
  simp

theorem wElt_conj_diagElt_inv_mem_borel (q : ℚ) (hq : q ≠ 0) :
    ((diagElt q hq)⁻¹ * wElt)⁻¹ * wElt ∈ borel := by
  rw [mem_borel_iff]
  simp only [SpecialLinearGroup.coe_mul, coe_inv', coe_wElt, coe_diagElt, adjugate_fin_two,
    mul_fin_two]
  simp

/-- The flags `B` and `wB` are distinct points of `G ⧸ B = ℙ¹(ℚ)`. -/
theorem mk_wElt_ne_mk_one : (wElt : SL2 ⧸ borel) ≠ ((1 : SL2) : SL2 ⧸ borel) := by
  rw [Ne, QuotientGroup.eq, mem_borel_iff]
  simp only [mul_one, coe_inv', coe_wElt, adjugate_fin_two]
  simp

/-- The pairing of the theta graph: `(v, i) ↦ (v + 1, i)`. -/
def thetaPair (p : Fin 2 × Fin 3) : Fin 2 × Fin 3 := (p.1 + 1, p.2)

/-- The theta graph: two vertices, the half-edges `(0, i)` and `(1, i)` paired (dual to the
two-triangle triangulation of the once-punctured torus). -/
def thetaP : TrivalentRibbonGraph where
  Vertex := Fin 2
  pair := thetaPair
  pair_involutive := by
    rintro ⟨v, i⟩
    fin_cases v <;> fin_cases i <;> rfl

/-- The transports `w, d, e` along the edges `0, 1, 2`, read from vertex `0`. -/
def edgeTransport : Fin 3 → SL2 := ![wElt, dElt, eElt]

/-- The transport along the half-edge `h` of `θ`: `edgeTransport` from vertex `0`, its inverse
from vertex `1`. -/
def thetaTransport (h : Fin 2 × Fin 3) : SL2 :=
  if h.1 = 0 then edgeTransport h.2 else (edgeTransport h.2)⁻¹

/-- The `SL₂(ℚ)`-local system on `θ` with transports `w = [[0, -1], [1, 0]]`, `diag(2, 1/2)`,
`diag(3, 1/3)` from vertex `0` to vertex `1` (their inverses back).
Catalogue: qt-def-moduli-spaces-x-g-and-a-g-of-framed-decorated-unipotent-g-lo. -/
def thetaConnection_prepWitness : Connection SL2 thetaP 1 where
  transport := thetaTransport
  transport_pair := by
    change ∀ h : Fin 2 × Fin 3, thetaPair h ≠ h →
      thetaTransport (thetaPair h) * thetaTransport h = 1
    rintro ⟨v, i⟩ -
    fin_cases v <;> simp [thetaPair, thetaTransport]
  transport_leg := by
    change ∀ h : Fin 2 × Fin 3, thetaPair h = h → _
    rintro ⟨v, i⟩ hh
    fin_cases v <;> simp [thetaPair] at hh

/-- The flag `B` (the line `⟨e₁⟩`). -/
abbrev flagOne : SL2 ⧸ borel := ((1 : SL2) : SL2 ⧸ borel)

/-- The flag `wB` (the line `⟨e₂⟩`). -/
abbrev flagW : SL2 ⧸ borel := (wElt : SL2 ⧸ borel)

/-- The flags at the corners: `B, wB, B` at vertex `0` and `wB, B, wB` at vertex `1`. -/
def thetaFlag (c : Fin 2 × Fin 3) : SL2 ⧸ borel :=
  ![![flagOne, flagW, flagOne], ![flagW, flagOne, flagW]] c.1 c.2

theorem thetaFlag_flat (c : Fin 2 × Fin 3) :
    thetaFlag (thetaPair (c.1, c.2 + 1)) = thetaTransport (c.1, c.2 + 1) • thetaFlag c := by
  obtain ⟨v, i⟩ := c
  fin_cases v <;> fin_cases i <;>
    simp only [thetaPair, thetaTransport, thetaFlag, edgeTransport, dElt, eElt] <;> symm
  · exact smul_mk_eq (by simpa using diagElt_mem_borel 2 two_ne_zero)
  · exact smul_mk_eq (by simpa using wElt_conj_diagElt_mem_borel 3 three_ne_zero)
  · exact smul_mk_eq (by simp)
  · exact smul_mk_eq (by simpa using wElt_conj_diagElt_inv_mem_borel 2 two_ne_zero)
  · exact smul_mk_eq (by simpa using borel.inv_mem (diagElt_mem_borel 3 three_ne_zero))
  · exact smul_mk_eq (by simp)

/-- The framed `SL₂(ℚ)`-local system on `θ`: the connection `thetaConnection_prepWitness` with
the flags `B, wB, B` at the corners of vertex `0` and `wB, B, wB` at those of vertex `1`, flat
along the face (face monodromy `diag(4/9, 9/4)` at `(0, 0)`).
Catalogue: qt-def-moduli-spaces-x-g-and-a-g-of-framed-decorated-unipotent-g-lo. -/
def thetaFramed_prepWitness : FlaggedLocalSystem SL2 thetaP borel 1 where
  conn := thetaConnection_prepWitness
  flag := thetaFlag
  flag_flat c _ := thetaFlag_flat c

/-- The framing of `thetaFramed_prepWitness` is not constant: the flags at the corners `(0, 0)`
and `(0, 1)` are the distinct points `B ≠ wB` of `ℙ¹(ℚ)`.
Catalogue: qt-def-moduli-spaces-x-g-and-a-g-of-framed-decorated-unipotent-g-lo. -/
theorem thetaFramed_prepWitness_flag_ne :
    thetaFramed_prepWitness.flag ((0 : Fin 2), (1 : Fin 3)) ≠
      thetaFramed_prepWitness.flag ((0 : Fin 2), (0 : Fin 3)) :=
  mk_wElt_ne_mk_one

/-- The pairing of `θ̃`: `((v, s), i) ↦ ((v + 1, s + [i = 0]), i)`. -/
def thetaCoverPair (p : (Fin 2 × Fin 2) × Fin 3) : (Fin 2 × Fin 2) × Fin 3 :=
  ((p.1.1 + 1, p.1.2 + if p.2 = 0 then 1 else 0), p.2)

/-- The double cover `θ̃` of `θ`: vertices `(v, s)`, the sheet `s` switched along edge `0`. -/
def thetaCover : TrivalentRibbonGraph where
  Vertex := Fin 2 × Fin 2
  pair := thetaCoverPair
  pair_involutive := by
    rintro ⟨⟨v, s⟩, i⟩
    fin_cases v <;> fin_cases s <;> fin_cases i <;> rfl

/-- The projection `θ̃ → θ`, `(v, s) ↦ v`: a map of ribbon graphs, two-to-one on vertices, from the
connected double cover of `θ` switching sheets along edge `0`.
Catalogue: qt-con-embedding-of-x-g-s-into-x-g-s-via-a-double-cover-ramified-at. -/
def thetaCoverProj_prepWitness : Hom thetaCover thetaP where
  toFun h := (h.1.1, h.2)
  map_add_one _ := rfl
  map_pair _ := rfl
  map_inner h _ e := by
    have h1 := congrArg Prod.fst e
    change h.1.1 + 1 = h.1.1 at h1
    simp at h1

/-- Maps of ribbon graphs need not be injective on vertices: the vertex projection `(v, s) ↦ v`
with its compatibilities is a map `θ̃ → θ` identifying the two sheets. Catches a `Hom` that
demands injectivity (an embedding), which would leave no two-to-one covering and no
`DoubleCover` at all.
Catalogue: qt-con-embedding-of-x-g-s-into-x-g-s-via-a-double-cover-ramified-at. -/
theorem hom_mk_thetaCover_not_injective :
    ¬ Function.Injective (Hom.mk (Γ' := thetaCover) (Γ := thetaP) (fun h => (h.1.1, h.2))
      thetaCoverProj_prepWitness.map_add_one thetaCoverProj_prepWitness.map_pair
      thetaCoverProj_prepWitness.map_inner).vert := by
  intro h
  have h1 := @h ((0 : Fin 2), (0 : Fin 2)) ((0 : Fin 2), (1 : Fin 2)) rfl
  exact absurd (congrArg Prod.snd h1) (by decide)

/-- The face step on `θ`: from the corner `(0, 0)` the face path leaves along the half-edge `1`
and reaches the corner `(1, 1)`, then `(0, 2)`, `(1, 0)`, `(0, 1)`: the single face of `θ` (the
one puncture of the torus) turns through every corner. Catches the face step that lands on the
corner on the other side of the arriving half-edge (stuck at corner index `0`, period `2`).
Catalogue: qt-def-moduli-spaces-x-g-and-a-g-of-framed-decorated-unipotent-g-lo. -/
theorem thetaP_faceSucc_face :
    (thetaP.faceSucc ((0 : Fin 2), (0 : Fin 3))).2.val = 1 ∧
      (thetaP.faceSucc^[2] ((0 : Fin 2), (0 : Fin 3))).2.val = 2 ∧
      (thetaP.faceSucc^[3] ((0 : Fin 2), (0 : Fin 3))).2.val = 0 ∧
      (thetaP.faceSucc^[4] ((0 : Fin 2), (0 : Fin 3))).2.val = 1 := by
  decide

end Prep

namespace Prep

open CategoryTheory

/-- The hexagon `H_v` has exactly six vertices `(i, j)`, `i ≠ j`: neither the empty nor the
one-point type.
Catalogue: qt-con-the-elements-g-a-attached-to-oriented-edges-of-the-hexagons. -/
theorem card_hexagonVertex : Fintype.card HexagonVertex = 6 := by
  decide

/-- The hexagon `H_v` has exactly twelve oriented edges (six of type `p`, six of type `q`):
neither the empty nor the one-point type.
Catalogue: qt-con-the-elements-g-a-attached-to-oriented-edges-of-the-hexagons. -/
theorem card_hexagonEdge : Fintype.card HexagonEdge = 12 := by
  decide

/-- One face step from the corner `(0, 0)` of `θ` transports by `diag(2, 1/2)`, not by the
identity.
Catalogue: qt-con-monodromy-invariant-affine-flags-at-a-vertex-of-a-decorated. -/
theorem thetaConnection_facePathTransport_one :
    thetaConnection_prepWitness.facePathTransport 1 ((0 : Fin 2), (0 : Fin 3)) = dElt := by
  show 1 * dElt = dElt
  exact one_mul dElt

/-- The single face of `θ` passes through all six corners. -/
theorem thetaP_minimalPeriod_faceSucc :
    Function.minimalPeriod thetaP.faceSucc ((0 : Fin 2), (0 : Fin 3)) = 6 := by
  have h6 : Function.IsPeriodicPt thetaP.faceSucc 6 ((0 : Fin 2), (0 : Fin 3)) := by
    show thetaP.faceSucc^[6] _ = _
    decide
  have hd := h6.minimalPeriod_dvd
  have hpos := h6.minimalPeriod_pos (by norm_num)
  have hfix := Function.iterate_minimalPeriod (f := thetaP.faceSucc)
    (x := ((0 : Fin 2), (0 : Fin 3)))
  have hle := Nat.le_of_dvd (by norm_num) hd
  generalize Function.minimalPeriod thetaP.faceSucc ((0 : Fin 2), (0 : Fin 3)) = m
    at hd hpos hfix hle ⊢
  interval_cases m
  all_goals (try rfl)
  all_goals exact absurd hfix (by decide)

/-- The face monodromy of `θ` at the corner `(0, 0)` is `w⁻¹ e d⁻¹ w e⁻¹ d = diag(4/9, 9/4)`, not
the identity.
Catalogue: qt-con-monodromy-invariant-affine-flags-at-a-vertex-of-a-decorated. -/
theorem thetaConnection_faceMonodromy :
    ((thetaConnection_prepWitness.faceMonodromy ((0 : Fin 2), (0 : Fin 3)) : SL2) :
      Matrix (Fin 2) (Fin 2) ℚ) = !![4 / 9, 0; 0, 9 / 4] := by
  rw [Connection.faceMonodromy, thetaP_minimalPeriod_faceSucc]
  show ((1 * wElt⁻¹ * eElt * dElt⁻¹ * wElt * eElt⁻¹ * dElt : SL2) :
    Matrix (Fin 2) (Fin 2) ℚ) = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dElt, eElt, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;>
    norm_num

/-- `X_{SL₂(ℚ), t}` has two distinct points: the flag triples `(B, B, B)` and `(B, wB, B)` on the
tripod are not `G`-equivalent (rules out the empty and one-point type).
Catalogue: qt-def-moduli-spaces-x-g-and-a-g-of-framed-decorated-unipotent-g-lo. -/
theorem tripod_framedModuli_ne :
    (Quotient.mk'' (tripodSystem borel 1 ![flagOne, flagOne, flagOne]) :
        tripod.FramedModuli SL2 borel) ≠
      Quotient.mk'' (tripodSystem borel 1 ![flagOne, flagW, flagOne]) := by
  rw [Ne, tripod_framedModuli_mk_eq_iff]
  rintro ⟨g, hg⟩
  have h0 : g • flagOne = flagOne := hg 0
  have h1 : g • flagOne = flagW := hg 1
  exact mk_wElt_ne_mk_one (h1.symm.trans h0)

/-- `A_{SL₂(ℚ), t}` (decorations in `G ⧸ B`, twist `1`) has two distinct points: the triples
`(B, B, B)` and `(B, wB, B)` on the tripod are not `G`-equivalent (rules out the empty and
one-point type).
Catalogue: qt-def-moduli-spaces-x-g-and-a-g-of-framed-decorated-unipotent-g-lo. -/
theorem tripod_decoratedModuli_ne :
    (Quotient.mk'' (tripodSystem borel 1 ![flagOne, flagOne, flagOne]) :
        tripod.DecoratedModuli SL2 borel 1) ≠
      Quotient.mk'' (tripodSystem borel 1 ![flagOne, flagW, flagOne]) := by
  rw [Ne, tripod_decoratedModuli_mk_eq_iff]
  rintro ⟨g, hg⟩
  have h0 : g • flagOne = flagOne := hg 0
  have h1 : g • flagOne = flagW := hg 1
  exact mk_wElt_ne_mk_one (h1.symm.trans h0)

/-- The trivial `SL₂(ℚ)`-local system on `θ` (helper test object). -/
def thetaTrivialConn : Connection SL2 theta 1 where
  transport _ := 1
  transport_pair _ _ := by simp
  transport_leg _ _ := rfl

/-- Transport of the trivial local system along any face path is `1`. -/
theorem thetaTrivialConn_facePathTransport (n : ℕ) (c : theta.Vertex × Fin 3) :
    thetaTrivialConn.facePathTransport n c = 1 := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [Connection.facePathTransport, ih]
    exact one_mul (1 : SL2)

/-- The corner `(0, 0)` of `θ`, one per puncture (helper test object). -/
def thetaCorners : {c : Fin 1 → theta.Vertex × Fin 3 // theta.IsPunctureCorners c} :=
  ⟨_, theta_isPunctureCorners⟩

/-- The point of `X'_{G,S}` over the trivial local system on `θ` with the point `(1, F)` of `G̃` at
the puncture (helper test object). -/
def thetaFibrePt (F : SL2 ⧸ borel) : theta.FramedFibreProduct SL2 borel thetaCorners :=
  ⟨(thetaTrivialConn, fun _ => ⟨(1, F), one_smul _ _⟩),
    fun k => (thetaTrivialConn_facePathTransport _ (thetaCorners.1 k)).symm⟩

/-- The stack `X_{SL₂(ℚ), θ}` has two distinct objects: the trivial local system framed at the
puncture by `B` and by `wB` (rules out the empty and one-point object type).
Catalogue: qt-con-the-moduli-stack-x-g-s-as-a-cartesian-square-over-h-n-and-h. -/
theorem theta_framedStack_ne :
    (ActionCategory.objEquiv _ _ (thetaFibrePt flagOne) :
        theta.FramedStack SL2 borel thetaCorners) ≠
      ActionCategory.objEquiv _ _ (thetaFibrePt flagW) := by
  intro h
  have e := congrArg (fun p : theta.FramedFibreProduct SL2 borel thetaCorners => (p.1.2 0).1.2)
    ((ActionCategory.objEquiv _ _).injective h)
  exact mk_wElt_ne_mk_one e.symm

/-- The pullback of the framed system on `θ` to the double cover `θ̃` carries, at the corner
`((0, 1), 1)`, the transport `diag(2, 1/2)` and the flag `wB` (not the trivial system).
Catalogue: qt-con-embedding-of-x-g-s-into-x-g-s-via-a-double-cover-ramified-at. -/
theorem thetaFramed_pullback_apply :
    (thetaFramed_prepWitness.pullback thetaCoverProj_prepWitness).conn.transport
        (((0 : Fin 2), (1 : Fin 2)), (1 : Fin 3)) = dElt ∧
      (thetaFramed_prepWitness.pullback thetaCoverProj_prepWitness).flag
        (((0 : Fin 2), (1 : Fin 2)), (1 : Fin 3)) = flagW :=
  ⟨rfl, rfl⟩

/-- The monogon has a puncture face through the corner `0` and a boundary face through the corner
`1` (the predicate is neither always true nor always false).
Catalogue: qt-con-embedding-of-x-g-s-into-x-g-s-via-a-double-cover-ramified-at. -/
theorem monogon_isPunctureFace :
    monogon.IsPunctureFace ((), 0) ∧ ¬ monogon.IsPunctureFace ((), 1) :=
  ⟨monogonDoubleCover.branch_puncture, fun h => h 0 rfl⟩

/-- The framed system on the monogon with trivial transport and flags `f₀, f₁, f₁` at its corners
(helper test object). -/
def monogonFlagSystem {G : Type*} [Group G] (B : Subgroup G) (f₀ f₁ : G ⧸ B) :
    FlaggedLocalSystem G monogon B 1 where
  conn := ⟨fun _ => 1, fun _ _ => by simp, fun _ _ => rfl⟩
  flag c := ![f₀, f₁, f₁] c.2
  flag_flat c hc := by
    obtain ⟨⟨⟩, i⟩ := c
    fin_cases i
    · exact (one_smul G f₀).symm
    · exact absurd rfl hc
    · exact (one_smul G f₁).symm

/-- `i : X_{G,S} → X_{G,S̃}` separates the trivial framings `(B, B, B)` and `(B, wB, wB)` of the
monogon (it is not a constant map).
Catalogue: qt-con-embedding-of-x-g-s-into-x-g-s-via-a-double-cover-ramified-at. -/
theorem monogonDoubleCover_embedding_ne :
    monogonDoubleCover.embedding borel
        (Quotient.mk'' (monogonFlagSystem borel flagOne flagOne)) ≠
      monogonDoubleCover.embedding borel
        (Quotient.mk'' (monogonFlagSystem borel flagOne flagW)) := by
  intro h
  have h' : (Quotient.mk'' ((monogonFlagSystem borel flagOne flagOne).pullback
      monogonDoubleCover.proj) : monogonCover.FramedModuli SL2 borel) =
      Quotient.mk'' ((monogonFlagSystem borel flagOne flagW).pullback monogonDoubleCover.proj) := h
  obtain ⟨φ, hφ⟩ := Quotient.exact' h'
  have h0 : φ (0 : Fin 2) • flagOne = flagOne :=
    congrFun (congrArg FlaggedLocalSystem.flag hφ) ((0 : Fin 2), (0 : Fin 3))
  have h1 : φ (0 : Fin 2) • flagW = flagOne :=
    congrFun (congrArg FlaggedLocalSystem.flag hφ) ((0 : Fin 2), (1 : Fin 3))
  exact mk_wElt_ne_mk_one (smul_left_cancel _ (h1.trans h0.symm))

/-- The pullback `f^*` on gauge classes along the projection of the ramified cover of the monogon
separates the framings `(B, B, B)` and `(B, wB, wB)` (it is not a constant map).
Catalogue: qt-con-embedding-of-x-g-s-into-x-g-s-via-a-double-cover-ramified-at. -/
theorem monogonDoubleCover_proj_pullbackModuli_ne :
    monogonDoubleCover.proj.pullbackModuli borel 1
        (Quotient.mk'' (monogonFlagSystem borel flagOne flagOne)) ≠
      monogonDoubleCover.proj.pullbackModuli borel 1
        (Quotient.mk'' (monogonFlagSystem borel flagOne flagW)) :=
  monogonDoubleCover_embedding_ne

/-- The framed system on the cover of the monogon with trivial transport and flags `a, b, c` at
the corners of sheet `0`, `a, c, b` at those of sheet `1` (helper test object). -/
def coverFlagSystem {G : Type*} [Group G] (B : Subgroup G) (a b c : G ⧸ B) :
    FlaggedLocalSystem G monogonCover B 1 where
  conn := ⟨fun _ => 1, fun _ _ => by simp, fun _ _ => rfl⟩
  flag x := ![![a, b, c], ![a, c, b]] x.1 x.2
  flag_flat x hx := by
    obtain ⟨(v : Fin 2), i⟩ := x
    fin_cases v <;> fin_cases i
    all_goals (try exact absurd rfl hx)
    all_goals exact (one_smul G _).symm

/-- The deck involution `σ^*` of `X_{SL₂(ℚ), S̃}` moves the class of the framing `(B, B, wB)`,
`(B, wB, B)` of the two sheets (it is not the identity).
Catalogue: qt-con-embedding-of-x-g-s-into-x-g-s-via-a-double-cover-ramified-at. -/
theorem monogonDoubleCover_involution_ne :
    monogonDoubleCover.involution borel
        (Quotient.mk'' (coverFlagSystem borel flagOne flagOne flagW)) ≠
      (Quotient.mk'' (coverFlagSystem borel flagOne flagOne flagW) :
        monogonCover.FramedModuli SL2 borel) := by
  intro h
  have h' : (Quotient.mk'' ((coverFlagSystem borel flagOne flagOne flagW).pullback
      monogonDoubleCover.deck) : monogonCover.FramedModuli SL2 borel) =
      Quotient.mk'' (coverFlagSystem borel flagOne flagOne flagW) := h
  obtain ⟨φ, hφ⟩ := Quotient.exact' h'
  have h0 : φ (0 : Fin 2) • flagOne = flagOne :=
    congrFun (congrArg FlaggedLocalSystem.flag hφ) ((0 : Fin 2), (0 : Fin 3))
  have h1 : φ (0 : Fin 2) • flagOne = flagW :=
    congrFun (congrArg FlaggedLocalSystem.flag hφ) ((0 : Fin 2), (1 : Fin 3))
  exact mk_wElt_ne_mk_one (h1.symm.trans h0)

end Prep

namespace PinnedSL2

open Matrix MatrixGroups Matrix.SpecialLinearGroup

variable {K : Type*} [Field K]

theorem mem_upperBorel {g : SL(2, K)} :
    g ∈ upperBorel ↔ (g : Matrix (Fin 2) (Fin 2) K) 1 0 = 0 := by
  change (g : Matrix (Fin 2) (Fin 2) K).BlockTriangular id ↔ _
  refine ⟨fun h => @h 1 0 (by decide), fun h i j hij => ?_⟩
  fin_cases i <;> fin_cases j <;> simp_all

theorem mem_lowerBorel {g : SL(2, K)} :
    g ∈ lowerBorel ↔ (g : Matrix (Fin 2) (Fin 2) K) 0 1 = 0 := by
  change (g : Matrix (Fin 2) (Fin 2) K).BlockTriangular OrderDual.toDual ↔ _
  refine ⟨fun h => @h 0 1 (OrderDual.toDual_lt_toDual.mpr (by decide)), fun h i j hij => ?_⟩
  rw [OrderDual.toDual_lt_toDual] at hij
  fin_cases i <;> fin_cases j <;> simp_all

theorem mem_unipotentPos {g : SL(2, K)} :
    g ∈ unitriangularSubgroup id Function.injective_id ↔ (g : Matrix (Fin 2) (Fin 2) K) 1 0 = 0 ∧
      (g : Matrix (Fin 2) (Fin 2) K) 0 0 = 1 ∧ (g : Matrix (Fin 2) (Fin 2) K) 1 1 = 1 := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    have h := congrFun ((diagonalHom id Function.injective_id).mem_ker.mp hx)
    exact ⟨mem_upperBorel.mp x.2, h 0, h 1⟩
  · rintro ⟨h10, h00, h11⟩
    refine ⟨⟨g, mem_upperBorel.mpr h10⟩, (MonoidHom.mem_ker).mpr ?_, rfl⟩
    funext i; fin_cases i
    exacts [h00, h11]

theorem mem_unipotentNeg {g : SL(2, K)} :
    g ∈ unitriangularSubgroup (OrderDual.toDual : Fin 2 → (Fin 2)ᵒᵈ)
      OrderDual.toDual.injective ↔ (g : Matrix (Fin 2) (Fin 2) K) 0 1 = 0 ∧
      (g : Matrix (Fin 2) (Fin 2) K) 0 0 = 1 ∧ (g : Matrix (Fin 2) (Fin 2) K) 1 1 = 1 := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    have h := congrFun ((diagonalHom _ OrderDual.toDual.injective).mem_ker.mp hx)
    exact ⟨mem_lowerBorel.mp x.2, h 0, h 1⟩
  · rintro ⟨h01, h00, h11⟩
    refine ⟨⟨g, mem_lowerBorel.mpr h01⟩, (MonoidHom.mem_ker).mpr ?_, rfl⟩
    funext i; fin_cases i
    exacts [h00, h11]

theorem mem_cartan {g : SL(2, K)} : g ∈ (upperBorel ⊓ lowerBorel : Subgroup (SL(2, K))) ↔
    (g : Matrix (Fin 2) (Fin 2) K) 1 0 = 0 ∧ (g : Matrix (Fin 2) (Fin 2) K) 0 1 = 0 := by
  rw [Subgroup.mem_inf, mem_upperBorel, mem_lowerBorel]

/-- `y(1) x(-1) y(1) = (0 -1; 1 0)`, the matrix the source gives for `s_i` (characterisation). -/
theorem weylElement_coe :
    ((weylElement : SL(2, K)) : Matrix (Fin 2) (Fin 2) K) = !![0, -1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [weylElement, Matrix.mul_apply, Fin.sum_univ_two]

theorem upper_mul_upper (a b : K) :
    upperUnipotent a * upperUnipotent b = upperUnipotent (a + b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]

theorem upper_zero : upperUnipotent (0 : K) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Every element of `SL₂(K)` is a product of diagonal, upper and lower unipotent elements. -/
theorem sl2_closure {S : Subgroup (SL(2, K))} (hU : ∀ a, upperUnipotent a ∈ S)
    (hL : ∀ b, lowerUnipotent b ∈ S) (hD : ∀ t, diagonalUnit t ∈ S) (g : SL(2, K)) :
    g ∈ S := by
  have key : ∀ g : SL(2, K), (g : Matrix (Fin 2) (Fin 2) K) 0 0 ≠ 0 → g ∈ S := by
    intro g hg
    have hdet := g.2
    rw [det_fin_two] at hdet
    have : g = lowerUnipotent
          ((g : Matrix (Fin 2) (Fin 2) K) 1 0 / (g : Matrix (Fin 2) (Fin 2) K) 0 0) *
        diagonalUnit (Units.mk0 _ hg) * upperUnipotent
          ((g : Matrix (Fin 2) (Fin 2) K) 0 1 / (g : Matrix (Fin 2) (Fin 2) K) 0 0) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      all_goals first | (field_simp; done) | (field_simp; linear_combination hdet)
    rw [this]
    exact mul_mem (mul_mem (hL _) (hD _)) (hU _)
  by_cases h : (g : Matrix (Fin 2) (Fin 2) K) 0 0 = 0
  · have hdet := g.2
    rw [det_fin_two, h] at hdet
    have hc : ((upperUnipotent 1 * g : SL(2, K)) : Matrix (Fin 2) (Fin 2) K) 0 0 ≠ 0 := by
      simp [Matrix.mul_apply, Fin.sum_univ_two, h]
      intro h10; simp [h10] at hdet
    have hg : upperUnipotent (-1) * (upperUnipotent 1 * g) = g := by
      rw [← mul_assoc, upper_mul_upper, neg_add_cancel, upper_zero, one_mul]
    rw [← hg]
    exact mul_mem (hU _) (key _ hc)
  · exact key g h

theorem weylElement_sq_coe :
    ((weylElement : SL(2, K)) : Matrix (Fin 2) (Fin 2) K) ^ 2 = -1 := by
  rw [weylElement_coe]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two]

/-- In type `A₁`, a word whose product of `s_0 = (0 -1; 1 0)` is diagonal is trivial in `W`. -/
theorem weyl_injective_sl2 (ω : List (Fin 1))
    (h : (ω.map fun _ => (MonoidHom.id (SL(2, K))) weylElement).prod ∈
      (upperBorel ⊓ lowerBorel : Subgroup (SL(2, K)))) :
    (CoxeterMatrix.A 1).toCoxeterSystem.wordProd ω = 1 := by
  let cs := (CoxeterMatrix.A 1).toCoxeterSystem
  have hw : ∀ ω : List (Fin 1), cs.wordProd ω = cs.simple 0 ^ ω.length := by
    intro ω
    induction ω with
    | nil => simp
    | cons i ω ih =>
      rw [cs.wordProd_cons, ih, Subsingleton.elim i 0, List.length_cons, pow_succ']
  simp only [MonoidHom.id_apply, List.map_const', List.prod_replicate] at h
  rw [hw]
  obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' ω.length
  · rw [hk, pow_mul, cs.simple_sq, one_pow]
  · exfalso
    rw [hk] at h
    have hm := (mem_cartan.mp h).1
    rw [coe_pow, pow_succ, pow_mul, weylElement_sq_coe, weylElement_coe] at hm
    rcases neg_one_pow_eq_or (Matrix (Fin 2) (Fin 2) K) k with h1 | h1 <;> rw [h1] at hm <;>
      simp at hm

theorem unipotentPos_inf_cartan : (unitriangularSubgroup id Function.injective_id :
    Subgroup (SL(2, K))) ⊓ (upperBorel ⊓ lowerBorel) = ⊥ := by
  refine eq_bot_iff.mpr fun g hg => ?_
  obtain ⟨g10, g00, g11⟩ := mem_unipotentPos.mp hg.1
  obtain ⟨-, g01⟩ := mem_cartan.mp hg.2
  rw [Subgroup.mem_bot]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [g10, g00, g11, g01]

theorem unipotentNeg_inf_cartan : (unitriangularSubgroup (OrderDual.toDual : Fin 2 → (Fin 2)ᵒᵈ)
    OrderDual.toDual.injective : Subgroup (SL(2, K))) ⊓ (upperBorel ⊓ lowerBorel) = ⊥ := by
  refine eq_bot_iff.mpr fun g hg => ?_
  obtain ⟨g01, g00, g11⟩ := mem_unipotentNeg.mp hg.1
  obtain ⟨g10, -⟩ := mem_cartan.mp hg.2
  rw [Subgroup.mem_bot]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [g10, g00, g11, g01]

theorem upperBorel_le_normalizer : (upperBorel : Subgroup (SL(2, K))) ≤ Subgroup.normalizer
    ((unitriangularSubgroup id Function.injective_id : Subgroup (SL(2, K))) : Set (SL(2, K))) := by
  refine (Subgroup.normal_subgroupOf_iff_le_normalizer ?_).mp ?_
  · rintro _ ⟨x, _, rfl⟩; exact x.2
  · rw [unitriangularSubgroup, Subgroup.subgroupOf,
      Subgroup.comap_map_eq_self_of_injective (Subgroup.subtype_injective _)]
    infer_instance

theorem lowerBorel_le_normalizer : (lowerBorel : Subgroup (SL(2, K))) ≤ Subgroup.normalizer
    ((unitriangularSubgroup (OrderDual.toDual : Fin 2 → (Fin 2)ᵒᵈ) OrderDual.toDual.injective :
      Subgroup (SL(2, K))) : Set (SL(2, K))) := by
  refine (Subgroup.normal_subgroupOf_iff_le_normalizer ?_).mp ?_
  · rintro _ ⟨x, _, rfl⟩; exact x.2
  · rw [unitriangularSubgroup, Subgroup.subgroupOf,
      Subgroup.comap_map_eq_self_of_injective (Subgroup.subtype_injective _)]
    infer_instance

theorem upperBorel_eq_sup : (upperBorel : Subgroup (SL(2, K))) =
    upperBorel ⊓ lowerBorel ⊔ unitriangularSubgroup id Function.injective_id := by
  refine le_antisymm (fun g hg => ?_) (sup_le inf_le_left fun _ ⟨x, _, hx⟩ => hx ▸ x.2)
  have g10 := mem_upperBorel.mp hg
  have hdet := g.2
  rw [det_fin_two, g10, mul_zero, sub_zero] at hdet
  have h0 : (g : Matrix (Fin 2) (Fin 2) K) 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hdet
  have h11 : ((g : Matrix (Fin 2) (Fin 2) K) 0 0)⁻¹ = (g : Matrix (Fin 2) (Fin 2) K) 1 1 :=
    inv_eq_of_mul_eq_one_right hdet
  have : g = diagonalUnit (Units.mk0 _ h0) * upperUnipotent
      ((g : Matrix (Fin 2) (Fin 2) K) 0 1 * (g : Matrix (Fin 2) (Fin 2) K) 1 1) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, g10, h11]
    linear_combination (-(g : Matrix (Fin 2) (Fin 2) K) 0 1) * hdet
  rw [this]
  exact mul_mem (Subgroup.mem_sup_left (mem_cartan.mpr (by simp)))
    (Subgroup.mem_sup_right (mem_unipotentPos.mpr (by simp)))

theorem lowerBorel_eq_sup : (lowerBorel : Subgroup (SL(2, K))) = upperBorel ⊓ lowerBorel ⊔
    unitriangularSubgroup (OrderDual.toDual : Fin 2 → (Fin 2)ᵒᵈ) OrderDual.toDual.injective := by
  refine le_antisymm (fun g hg => ?_) (sup_le inf_le_right fun _ ⟨x, _, hx⟩ => hx ▸ x.2)
  have g01 := mem_lowerBorel.mp hg
  have hdet := g.2
  rw [det_fin_two, g01, zero_mul, sub_zero] at hdet
  have h0 : (g : Matrix (Fin 2) (Fin 2) K) 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hdet
  have h11 : ((g : Matrix (Fin 2) (Fin 2) K) 0 0)⁻¹ = (g : Matrix (Fin 2) (Fin 2) K) 1 1 :=
    inv_eq_of_mul_eq_one_right hdet
  have : g = lowerUnipotent
      ((g : Matrix (Fin 2) (Fin 2) K) 1 0 * (g : Matrix (Fin 2) (Fin 2) K) 1 1) *
      diagonalUnit (Units.mk0 _ h0) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, g01, h11]
    linear_combination (-(g : Matrix (Fin 2) (Fin 2) K) 1 0) * hdet
  rw [this]
  exact mul_mem (Subgroup.mem_sup_right (mem_unipotentNeg.mpr (by simp)))
    (Subgroup.mem_sup_left (mem_cartan.mpr (by simp)))

/-- In a Coxeter group of type `A₁`, reduced words have length at most one. -/
theorem isReduced_length_le_one {W : Type*} [Group W] (cs : CoxeterSystem (CoxeterMatrix.A 1) W)
    (ω : List (Fin 1)) (h : cs.IsReduced ω) : ω.length ≤ 1 := by
  match ω, h with
  | [], _ => simp
  | [_], _ => simp
  | i :: j :: rest, h =>
    have hij : cs.wordProd (i :: j :: rest) = cs.wordProd rest := by
      rw [Subsingleton.elim j i, cs.wordProd_cons, cs.wordProd_cons, ← mul_assoc,
        cs.simple_mul_simple_self, one_mul]
    have := cs.length_wordProd_le rest
    rw [← hij, h] at this
    simp at this

/-- The Coxeter group of type `A₁` is finite. -/
theorem finite_A1 : Finite (CoxeterMatrix.A 1).Group := by
  let cs := (CoxeterMatrix.A 1).toCoxeterSystem
  refine Finite.of_surjective (fun b : Bool => if b then cs.simple 0 else 1) fun w => ?_
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  match ω, isReduced_length_le_one cs ω hω with
  | [], _ => exact ⟨false, rfl⟩
  | [i], _ => exact ⟨true, by simp [cs.wordProd_singleton, Subsingleton.elim i 0]⟩

/-- The diagonal subgroup of `SL₂(K)` is generated by the `diagonalUnit t`. -/
theorem cartan_eq_closure : (upperBorel ⊓ lowerBorel : Subgroup (SL(2, K))) =
    Subgroup.closure
      (⋃ _ : Fin 1, Set.range fun t => (MonoidHom.id (SL(2, K))) (diagonalUnit t)) := by
  refine le_antisymm (fun g hg => ?_) ((Subgroup.closure_le _).mpr ?_)
  · obtain ⟨g10, g01⟩ := mem_cartan.mp hg
    have hdet := g.2
    rw [det_fin_two, g10, g01, mul_zero, sub_zero] at hdet
    have h0 : (g : Matrix (Fin 2) (Fin 2) K) 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hdet
    have h11 : ((g : Matrix (Fin 2) (Fin 2) K) 0 0)⁻¹ = (g : Matrix (Fin 2) (Fin 2) K) 1 1 :=
      inv_eq_of_mul_eq_one_right hdet
    have : g = diagonalUnit (Units.mk0 _ h0) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [g10, g01, h11]
    rw [this]
    exact Subgroup.subset_closure (Set.mem_iUnion.mpr ⟨0, _, rfl⟩)
  · rintro _ hx
    obtain ⟨-, t, rfl⟩ := Set.mem_iUnion.mp hx
    exact mem_cartan.mpr (by simp)

/-- In rank one the coroot product is `diagonalUnit`, which is injective. -/
theorem coroot_prod_injective_sl2 (l : List (Fin 1)) (hl : l.Nodup) (t : Fin 1 → Kˣ)
    (h : (l.map fun i => (MonoidHom.id (SL(2, K))) (diagonalUnit (t i))).prod = 1) :
    ∀ i ∈ l, t i = 1 := by
  match l, hl with
  | [], _ => simp
  | [j], _ =>
    intro i hi
    rw [List.mem_singleton] at hi
    subst hi
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      MonoidHom.id_apply] at h
    ext
    simpa using congrArg (fun g : SL(2, K) => (g : Matrix (Fin 2) (Fin 2) K) 0 0) h
  | j :: k :: _, hl =>
    exact ((List.nodup_cons.mp hl).1 (by rw [Subsingleton.elim j k]; simp)).elim

end PinnedSL2

end ModuliSpaceSanity
