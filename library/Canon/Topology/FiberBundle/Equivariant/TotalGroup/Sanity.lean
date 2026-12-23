import Canon.Topology.FiberBundle.Equivariant.TotalGroup
import Mathlib.Topology.FiberBundle.Trivialization

open MulAction

universe u v w

namespace TotalGroupBundle

variable {Γ : Type w} [Group Γ] [TopologicalSpace Γ]

/-- For trivial structural group the base `X ×_e *` is `X` with its `G = Γ`-action:
`[γ] · [x] = [y]` iff `γ x = y`. Catches a trivial `Γ`-action on `X ×_π F` and a quotient
by all of `Γ` instead of `π`.
Catalogue: ht-def-g-bundle-with-total-group-gamma. -/
theorem quotientGroup_smul_mk_eq_mk_iff_of_bot (P : TotalGroupBundle.{u} Γ ⊥) (γ : Γ)
    (x y : P.X) :
    (QuotientGroup.mk γ : Γ ⧸ (⊥ : Subgroup Γ)) • Space.mk P PUnit.{u + 1} (x, PUnit.unit) =
      Space.mk P PUnit.{u + 1} (y, PUnit.unit) ↔ γ • x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
  have h' : (Quotient.mk _ (γ • x, PUnit.unit) :
      orbitRel.Quotient (⊥ : Subgroup Γ) (P.X × PUnit.{u + 1})) = Quotient.mk _ (y, PUnit.unit) :=
    h
  obtain ⟨n, hn⟩ := mem_orbit_iff.mp (orbitRel_apply.mp (Quotient.exact h'))
  have h1 : (n : Γ) = 1 := Subgroup.mem_bot.mp n.2
  have h2 := congrArg Prod.fst hn
  change (n : Γ) • y = γ • x at h2
  rw [h1, one_smul] at h2
  exact h2.symm

variable {π : Subgroup Γ} [π.Normal]

/-- Characterisation (fibre of `ξ`): `[x, f] = [x, f']` in `X ×_π F` forces `f = f'`, so the
fibre of `ξ` over `[x]` is a copy of `F`. Catches dropping the freeness of `π` on `X` and
`π` acting on the fibre factor alone.
Catalogue: ht-def-g-bundle-with-total-group-gamma. -/
theorem Space.eq_of_mk_eq_mk (P : TotalGroupBundle.{u} Γ π) {F : Type v} [TopologicalSpace F]
    [MulAction Γ F] (x : P.X) {f f' : F} (h : Space.mk P F (x, f) = Space.mk P F (x, f')) :
    f = f' := by
  obtain ⟨n, hn⟩ := mem_orbit_iff.mp (orbitRel_apply.mp (Quotient.exact h))
  have hx : n • x = x := congrArg Prod.fst hn
  have h1 : n = 1 := IsCancelSMul.eq_one_of_smul hx
  have h2 := congrArg Prod.snd hn
  subst h1
  simpa using h2.symm

/-- Characterisation (principal part): the orbit projection `X → X/π` has local trivialisations with
fibre `π` that carry the action of `π` to left multiplication, so it is a principal `π`-bundle.
Catches asking only for a free action of `π`.
Catalogue: ht-def-g-bundle-with-total-group-gamma. -/
theorem exists_trivialization [IsTopologicalGroup Γ] (P : TotalGroupBundle.{u} Γ π) (x : P.X) :
    ∃ e : Bundle.Trivialization π (Quotient.mk (orbitRel π P.X)), Quotient.mk _ x ∈ e.baseSet ∧
      ∀ n : π, ∀ y ∈ e.source, n • y ∈ e.source ∧ (e (n • y)).2 = n * (e y).2 := by
  classical
  obtain ⟨U, hU, hx, f, hf, h⟩ := IsPrincipalAction.exists_coordinate (π := π) x
  have hq : IsOpenQuotientMap (Quotient.mk (orbitRel π P.X)) :=
    MulAction.isOpenQuotientMap_quotientMk
  have hmem (y : P.X) : Quotient.mk (orbitRel π P.X) y ∈ Quotient.mk _ '' U ↔ y ∈ U := by
    refine ⟨fun ⟨z, hz, hzy⟩ ↦ ?_, fun hy ↦ ⟨y, hy, rfl⟩⟩
    obtain ⟨n, rfl⟩ := mem_orbit_iff.mp (orbitRel_apply.mp (Quotient.exact hzy.symm))
    exact (h n z hz).1
  let g (p : orbitRel.Quotient π P.X × π) : P.X := p.2 • (f p.1.out)⁻¹ • p.1.out
  have hg {y : P.X} (hy : y ∈ U) (n : π) : g (Quotient.mk _ y, n) = n • (f y)⁻¹ • y := by
    obtain ⟨m, hm⟩ := mem_orbit_iff.mp (orbitRel_apply.mp
      (Quotient.exact (Quotient.out_eq (Quotient.mk (orbitRel π P.X) y))))
    change n • (f (Quotient.out _))⁻¹ • Quotient.out _ = _
    rw [← hm, (h m y hy).2, mul_inv_rev, mul_smul, inv_smul_smul]
  refine ⟨{ toFun := fun y ↦ (Quotient.mk _ y, f y)
            invFun := g
            source := U
            target := (Quotient.mk _ '' U) ×ˢ Set.univ
            baseSet := Quotient.mk _ '' U
            map_source' := fun y hy ↦ ⟨⟨y, hy, rfl⟩, trivial⟩
            map_target' := ?_
            left_inv' := fun y hy ↦ by rw [hg hy, smul_inv_smul]
            right_inv' := ?_
            open_source := hU
            open_target := (hq.isOpenMap U hU).prod isOpen_univ
            continuousOn_toFun := hq.continuous.continuousOn.prodMk hf
            continuousOn_invFun := ?_
            open_baseSet := hq.isOpenMap U hU
            source_eq := Set.ext fun y ↦ (hmem y).symm
            target_eq := rfl
            proj_toFun := fun _ _ ↦ rfl }, ⟨x, hx, rfl⟩, h⟩
  · rintro ⟨_, n⟩ ⟨⟨y, hy, rfl⟩, -⟩
    rw [hg hy]
    exact (h n _ (h _ y hy).1).1
  · rintro ⟨_, n⟩ ⟨⟨y, hy, rfl⟩, -⟩
    rw [hg hy]
    refine Prod.ext (Quotient.sound (orbitRel_apply.mpr (mem_orbit_iff.mpr
      ⟨n * (f y)⁻¹, mul_smul _ _ _⟩))) ?_
    change f (n • (f y)⁻¹ • y) = n
    rw [(h n _ (h _ y hy).1).2, (h _ y hy).2, inv_mul_cancel, mul_one]
  · rintro ⟨_, n⟩ ⟨⟨y, hy, rfl⟩, -⟩
    refine ContinuousAt.continuousWithinAt ?_
    refine ((hq.prodMap IsOpenQuotientMap.id).continuousAt_comp_iff (x := (y, n))).mp ?_
    have h1 : ContinuousAt (fun p : P.X × π ↦ (f p.1)⁻¹) (y, n) :=
      ((hf.continuousAt (hU.mem_nhds hy)).comp (x := (y, n)) continuousAt_fst).inv
    refine (continuousAt_snd.smul (h1.smul continuousAt_fst)).congr ?_
    filter_upwards [(hU.preimage continuous_fst).mem_nhds (show (y, n).1 ∈ U from hy)] with p hp
    exact (hg hp p.2).symm

/-- Non-example: a discrete group that acts freely and transitively on a connected space, as the
discrete real numbers do on the real line, gives no principal bundle unless it is trivial. Catches
asking only for a free action of `π`.
Catalogue: ht-def-g-bundle-with-total-group-gamma. -/
theorem subsingleton_of_discreteTopology [DiscreteTopology Γ]
    (P : TotalGroupBundle.{u} Γ (⊤ : Subgroup Γ)) [ConnectedSpace P.X] [IsPretransitive Γ P.X] :
    Subsingleton Γ := by
  obtain ⟨x⟩ := (inferInstance : Nonempty P.X)
  obtain ⟨U, -, hx, f, hf, h⟩ := IsPrincipalAction.exists_coordinate (π := (⊤ : Subgroup Γ)) x
  have hU (y : P.X) : y ∈ U := by
    obtain ⟨γ, rfl⟩ := exists_smul_eq Γ x y
    exact (h ⟨γ, trivial⟩ x hx).1
  have hc : Continuous f := continuousOn_univ.mp (hf.mono fun y _ ↦ hU y)
  refine subsingleton_of_forall_eq 1 fun γ ↦ ?_
  have h1 := (h ⟨γ, trivial⟩ x hx).2
  rw [PreconnectedSpace.constant inferInstance hc (y := x), right_eq_mul] at h1
  exact congrArg Subtype.val h1

/-- Characterisation (diagonal action): `[n x, n f] = [x, f]` for `n ∈ π`. Catches a quotient by
`π` acting on the factor `X` alone.
Catalogue: ht-def-g-bundle-with-total-group-gamma. -/
theorem Space.mk_smul_smul (P : TotalGroupBundle.{u} Γ π) {F : Type v} [TopologicalSpace F]
    [MulAction Γ F] {n : Γ} (hn : n ∈ π) (x : P.X) (f : F) :
    Space.mk P F (n • x, n • f) = Space.mk P F (x, f) :=
  Quotient.sound (orbitRel_apply.mpr (mem_orbit_iff.mpr ⟨⟨n, hn⟩, rfl⟩))

end TotalGroupBundle

namespace EquivariantPrincipalBundle

variable {G : Type w} {π : Type v} [Group G] [TopologicalSpace G] [Group π] [TopologicalSpace π]

/-- For trivial `G` a `(G, π)`-bundle is an ordinary principal `π`-bundle: `[x] = [y]`
in the base iff `x` and `y` lie in one orbit of the whole group `e × π`. Catches taking `G`
instead of `π` as the structural group.
Catalogue: ht-def-equivariant-principal-bundle. -/
theorem mk_eq_mk_iff_of_subsingleton [Subsingleton G] (P : EquivariantPrincipalBundle.{u} G π)
    (x y : P.X) :
    TotalGroupBundle.Space.mk P PUnit.{u + 1} (x, PUnit.unit) =
      TotalGroupBundle.Space.mk P PUnit.{u + 1} (y, PUnit.unit) ↔ ∃ a : G × π, a • y = x := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := mem_orbit_iff.mp (orbitRel_apply.mp (Quotient.exact h))
    exact ⟨(n : G × π), congrArg Prod.fst hn⟩
  · rintro ⟨a, rfl⟩
    have ha : a ∈ (MonoidHom.fst G π).ker := MonoidHom.mem_ker.mpr (Subsingleton.elim _ _)
    exact Quotient.sound (orbitRel_apply.mpr (mem_orbit_iff.mpr ⟨⟨a, ha⟩, rfl⟩))

/-- Characterisation: `π = e × π` acts freely on `X`: `(e, n) x = x` forces `n = 1`. Catches
taking `G` instead of `π` as the structural group.
Catalogue: ht-def-equivariant-principal-bundle. -/
theorem eq_one_of_smul_eq (P : EquivariantPrincipalBundle.{u} G π) {n : π} {x : P.X}
    (h : ((1 : G), n) • x = x) : n = 1 := by
  have hmem : ((1 : G), n) ∈ (MonoidHom.fst G π).ker := MonoidHom.mem_ker.mpr rfl
  have := IsCancelSMul.eq_one_of_smul (G := (MonoidHom.fst G π).ker) (g := ⟨(1, n), hmem⟩)
    (x := x) h
  simpa using congrArg (fun a : (MonoidHom.fst G π).ker ↦ (a : G × π).2) this

/-- Characterisation (associated bundle): in `X ×_π F`, `[(g, n) x, n f] = [(g, 1) x, f]`:
`π` acts on the fibre through its own action and `G` acts trivially on it. Catches pulling `F`
back along the trivial homomorphism.
Catalogue: ht-def-equivariant-principal-bundle. -/
theorem associated_mk_smul (P : EquivariantPrincipalBundle.{u} G π) (F : Type*)
    [TopologicalSpace F] [MulAction π F] (g : G) (n : π) (x : P.X) (f : F) :
    letI := MulAction.compHom F (MonoidHom.snd G π)
    TotalGroupBundle.Space.mk P F ((g, n) • x, n • f) =
      TotalGroupBundle.Space.mk P F ((g, (1 : π)) • x, f) := by
  let := MulAction.compHom F (MonoidHom.snd G π)
  refine Quotient.sound (orbitRel_apply.mpr (mem_orbit_iff.mpr
    ⟨⟨((1 : G), n), MonoidHom.mem_ker.mpr rfl⟩, Prod.ext ?_ rfl⟩))
  show ((1 : G), n) • ((g, (1 : π)) • x) = (g, n) • x
  rw [← mul_smul]
  simp

/-- Characterisation (associated bundle, stated in `P.Associated F`): `[(g, n) x, n f] =
[(g, 1) x, f]`, so `π` acts on the fibre through its own action and `G` trivially. Catches
pulling `F` back along the trivial homomorphism `G × π → π`.
Catalogue: ht-def-equivariant-principal-bundle. -/
theorem associated_mk_smul' (P : EquivariantPrincipalBundle.{u} G π) (F : Type*)
    [TopologicalSpace F] [MulAction π F] (g : G) (n : π) (x : P.X) (f : F) :
    letI := MulAction.compHom F (MonoidHom.snd G π)
    (TotalGroupBundle.Space.mk P F ((g, n) • x, n • f) : P.Associated F) =
      TotalGroupBundle.Space.mk P F ((g, (1 : π)) • x, f) := by
  let := MulAction.compHom F (MonoidHom.snd G π)
  refine Quotient.sound (orbitRel_apply.mpr (mem_orbit_iff.mpr
    ⟨⟨((1 : G), n), MonoidHom.mem_ker.mpr rfl⟩, Prod.ext ?_ rfl⟩))
  show ((1 : G), n) • ((g, (1 : π)) • x) = (g, n) • x
  rw [← mul_smul]
  simp only [Prod.mk_mul_mk, one_mul, mul_one]

/-- Characterisation (fibre of the associated bundle): `[x, f] = [x, f']` in `P.Associated F`
forces `f = f'`, so the fibre of `X ×_π F → X/π` over `[x]` is a copy of the `π`-space `F`.
Catches dropping the freeness of `e × π` on `X`.
Catalogue: ht-def-equivariant-principal-bundle. -/
theorem associated_eq_of_mk_eq_mk (P : EquivariantPrincipalBundle.{u} G π) (F : Type*)
    [TopologicalSpace F] [MulAction π F] (x : P.X) {f f' : F} :
    letI := MulAction.compHom F (MonoidHom.snd G π)
    (TotalGroupBundle.Space.mk P F (x, f) : P.Associated F) =
        TotalGroupBundle.Space.mk P F (x, f') → f = f' := by
  let := MulAction.compHom F (MonoidHom.snd G π)
  exact TotalGroupBundle.Space.eq_of_mk_eq_mk P x

end EquivariantPrincipalBundle

namespace TwistedPrincipalBundle

variable {G : Type w} {π : Type v} [Group G] [TopologicalSpace G] [Group π] [TopologicalSpace π]

omit [TopologicalSpace G] [TopologicalSpace π] in
/-- Characterisation: in the total group `Γ = G ×_γ π`, `g n g⁻¹ = γ(g)(n)`. Catches a definition that drops
the twist (`Γ = G × π` for every `γ`).
Catalogue: ht-def-principal-g-gamma-pi-bundle-tom-dieck-nishida. -/
theorem inr_mul_inl_mul_inr_inv (γ : G →* MulAut π) (g : G) (n : π) :
    (SemidirectProduct.inr g * SemidirectProduct.inl n * SemidirectProduct.inr g⁻¹ :
      TotalGroup G π γ) = SemidirectProduct.inl (γ g n) :=
  (SemidirectProduct.inl_aut g n).symm

/-- For trivial `γ`, a principal `(G, γ, π)`-bundle is a principal `(G, π)`-bundle on
the same space, `(g, n)` acting as `⟨n, g⟩`. Catches a structural subgroup other than `π`.
Catalogue: ht-def-principal-g-gamma-pi-bundle-tom-dieck-nishida. -/
theorem exists_equivariantPrincipalBundle (P : TwistedPrincipalBundle.{u} G π 1) :
    ∃ Q : EquivariantPrincipalBundle.{u} G π, ∃ e : Q.X ≃ P.X, ∀ (g : G) (n : π) (x : Q.X),
      e ((g, n) • x) = (⟨n, g⟩ : TotalGroup G π 1) • e x := by
  let φ : G × π →* TotalGroup G π 1 :=
    { toFun := fun p ↦ ⟨p.2, p.1⟩, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  have hφ : Continuous φ := continuous_induced_rng.mpr (by exact continuous_swap)
  let : MulAction (G × π) P.X := MulAction.compHom P.X φ
  have : ContinuousSMul (G × π) P.X := ⟨(hφ.comp continuous_fst).smul continuous_snd⟩
  refine ⟨{ X := P.X, isPrincipalAction := ⟨fun x ↦ ?_⟩ }, Equiv.refl _, fun g n x ↦ rfl⟩
  obtain ⟨U, hU, hx, f, hf, h⟩ := IsPrincipalAction.exists_coordinate
    (π := (SemidirectProduct.rightHom : TotalGroup G π 1 →* G).ker) x
  refine ⟨U, hU, hx, fun y ↦ ⟨(1, (f y : TotalGroup G π 1).left), MonoidHom.mem_ker.mpr rfl⟩,
    Topology.IsInducing.subtypeVal.continuousOn_iff.mpr ?_, fun ⟨a, ha⟩ y hy ↦ ?_⟩
  · have h1 : Continuous (SemidirectProduct.equivProd : TotalGroup G π 1 → π × G) :=
      continuous_induced_dom
    exact continuousOn_const.prodMk
      (h1.fst.comp_continuousOn (continuous_subtype_val.comp_continuousOn hf))
  · have ha' : φ a ∈ (SemidirectProduct.rightHom : TotalGroup G π 1 →* G).ker :=
      MonoidHom.mem_ker.mpr (MonoidHom.mem_ker.mp ha)
    obtain ⟨h1, h2⟩ := h ⟨φ a, ha'⟩ y hy
    refine ⟨h1, Subtype.ext (Prod.ext ?_ ?_)⟩
    · change (1 : G) = a.1 * 1
      rw [show a.1 = 1 from MonoidHom.mem_ker.mp ha, mul_one]
    · exact congrArg (fun b : (SemidirectProduct.rightHom : TotalGroup G π 1 →* G).ker ↦
        (b : TotalGroup G π 1).left) h2

end TwistedPrincipalBundle

namespace TotalGroupBundle

variable {Γ : Type w} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] {π : Subgroup Γ}
  [π.Normal]

omit [TopologicalSpace Γ] [IsTopologicalGroup Γ] in
/-- Characterisation: `θ : π ⋊[c] Γ → Γ` restricts on `π` to the inclusion. Catches
`θ(n, γ) = γ`.
Catalogue: ht-con-associated-gamma-c-pi-bundle-from-a-normal-subgroup-quotient. -/
theorem conjTheta_inl (n : π) : conjTheta π (SemidirectProduct.inl n) = n := by
  simp [conjTheta]

/-- Characterisation: `θ*X` has the same `π`-orbits as `X`, so the base of the principal
`(Γ, c, π)`-bundle is `X/π`. Catches `θ(n, γ) = γ`.
Catalogue: ht-con-associated-gamma-c-pi-bundle-from-a-normal-subgroup-quotient. -/
theorem toTwisted_mk_eq_mk_iff (P : TotalGroupBundle.{u} Γ π) (x y : P.X) :
    Space.mk P.toTwisted PUnit.{u + 1} (x, PUnit.unit) =
        Space.mk P.toTwisted PUnit.{u + 1} (y, PUnit.unit) ↔
      Space.mk P PUnit.{u + 1} (x, PUnit.unit) = Space.mk P PUnit.{u + 1} (y, PUnit.unit) := by
  constructor
  · intro h
    obtain ⟨⟨a, ha⟩, hn⟩ := mem_orbit_iff.mp (orbitRel_apply.mp (Quotient.exact h))
    replace ha : a.right = 1 := MonoidHom.mem_ker.mp ha
    have hx : ((a.left : Γ) * a.right) • y = x := congrArg Prod.fst hn
    rw [ha, mul_one] at hx
    exact Quotient.sound (orbitRel_apply.mpr (mem_orbit_iff.mpr ⟨a.left, Prod.ext hx rfl⟩))
  · intro h
    obtain ⟨n, hn⟩ := mem_orbit_iff.mp (orbitRel_apply.mp (Quotient.exact h))
    have hx : (n : Γ) • y = x := congrArg Prod.fst hn
    refine Quotient.sound (orbitRel_apply.mpr (mem_orbit_iff.mpr
      ⟨⟨SemidirectProduct.inl n, MonoidHom.mem_ker.mpr rfl⟩, Prod.ext ?_ rfl⟩))
    show ((n : Γ) * 1) • y = x
    rw [mul_one, hx]

/-- Characterisation: every point of `(θ*X) ×_{c,π} π` is `[x, 1]` for some `x`, so the
associated `(Γ, c, π)`-bundle is the orbit projection `X → X/π`. Catches `Q` acting on the
fibre `π` by conjugation alone, without the translation by `n`.
Catalogue: ht-con-associated-gamma-c-pi-bundle-from-a-normal-subgroup-quotient. -/
theorem conjAssociated_exists_mk_one (P : TotalGroupBundle.{u} Γ π) (z : P.ConjAssociated) :
    letI := conjFibreAction π
    ∃ x : P.X, z = Space.mk P.toTwisted π (x, 1) := by
  obtain ⟨⟨x, m⟩, rfl⟩ := Quotient.exists_rep z
  change P.X at x
  let := conjFibreAction π
  refine ⟨(m : Γ)⁻¹ • x, Quotient.sound (orbitRel_apply.mpr (mem_orbit_iff.mpr
    ⟨⟨SemidirectProduct.inl m, MonoidHom.mem_ker.mpr rfl⟩, Prod.ext ?_ ?_⟩))⟩
  · show ((m : Γ) * 1) • (m : Γ)⁻¹ • x = x
    rw [mul_one, smul_inv_smul]
  · show m * MulAut.conjNormal (1 : Γ) 1 = m
    simp

/-- Characterisation (injectivity half): `[x, 1] = [y, 1]` in `(θ*X) ×_{c,π} π` iff `x = y`;
with `conjAssociated_exists_mk_one`, `x ↦ [x, 1]` is a bijection `X ≃ (θ*X) ×_{c,π} π`, so
the associated `(Γ, c, π)`-bundle is the orbit projection `X → X/π`. Catches `Q` acting on the
fibre `π` by conjugation alone.
Catalogue: ht-con-associated-gamma-c-pi-bundle-from-a-normal-subgroup-quotient. -/
theorem conjAssociated_mk_one_eq_mk_one_iff (P : TotalGroupBundle.{u} Γ π) (x y : P.X) :
    letI := conjFibreAction π
    (Space.mk P.toTwisted π (x, 1) : P.ConjAssociated) = Space.mk P.toTwisted π (y, 1) ↔
      x = y := by
  let := conjFibreAction π
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  obtain ⟨⟨a, ha⟩, hn⟩ := mem_orbit_iff.mp (orbitRel_apply.mp (Quotient.exact h))
  replace ha : a.right = 1 := MonoidHom.mem_ker.mp ha
  have hm : a.left * MulAut.conjNormal a.right 1 = 1 := congrArg Prod.snd hn
  rw [map_one, mul_one] at hm
  have hx : ((a.left : Γ) * a.right) • y = x := congrArg Prod.fst hn
  rw [hm, ha, Subgroup.coe_one, mul_one, one_smul] at hx
  exact hx.symm

/-- Degenerate case `π = ⊥`: the group `Q = ⊥ ⋊[c] Γ` acts on `θ*X` through the projection
`Q → Γ`, i.e. `θ*X` is `X` with its `Γ`-action. Catches a `θ` other than `n γ` on `π = ⊥`.
Catalogue: ht-con-associated-gamma-c-pi-bundle-from-a-normal-subgroup-quotient. -/
theorem toTwisted_smul_of_bot (P : TotalGroupBundle.{u} Γ ⊥)
    (q : TwistedPrincipalBundle.TotalGroup Γ (⊥ : Subgroup Γ) MulAut.conjNormal)
    (x : P.X) : (q • (show P.toTwisted.X from x) : P.X) = q.right • x := by
  have h : (q.left : Γ) = 1 := Subgroup.mem_bot.mp q.left.2
  change ((q.left : Γ) * q.right) • x = q.right • x
  rw [h, one_mul]

end TotalGroupBundle

