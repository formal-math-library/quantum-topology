import Canon.AlgebraicGeometry.AffineGrassmannian.Basic

noncomputable section

open WithConv

namespace HopfAlgebra

variable (k : Type*) [CommRing k] {H : Type*} [CommRing H] [HopfAlgebra k H]
  {HB : Type*} [CommRing HB] [HopfAlgebra k HB]

/-- The homomorphism `B(R) → G(R)`, `f ↦ f ∘ q`, of the map of affine group schemes
`Spec H_B → Spec H` given by a bialgebra map `q : H → H_B`; its range is `B(R) ⊆ G(R)`.
See more: frenkel-gaitsgory-local-geometric-langlands, §0.7, prose.
See more: frenkel-langlands-loop-groups, §10.4, prose.
See more: frenkel-lectures-langlands-cft, §9.7, p. 117, prose.
Catalogue: rt-def-iwahori-subgroup-3. -/
def Points.comap (q : H →ₐc[k] HB) (R : Type*) [CommRing R] [Algebra k R] :
    Points k HB R →* Points k H R :=
  Units.map
    { toFun := fun f => toConv (f.ofConv.comp (q : H →ₐ[k] HB))
      map_one' := congrArg toConv (by
        rw [AlgHom.convOne_def, ofConv_toConv, AlgHom.comp_assoc, BialgHom.counitAlgHom_comp])
      map_mul' := fun f g => by rw [AlgHom.convMul_comp_bialgHom_distrib, toConv_ofConv] }

end HopfAlgebra

namespace AlgebraicGeometry

open HopfAlgebra

variable (k : Type*) [CommRing k] (H : Type*) [CommRing H] [HopfAlgebra k H]
  {HB : Type*} [CommRing HB] [HopfAlgebra k HB] {HN : Type*} [CommRing HN] [HopfAlgebra k HN]

/-- The reduction homomorphism `G(R[[t]]) → G(R)`, evaluation at `t = 0`.
See more: frenkel-gaitsgory-local-geometric-langlands, §0.7, prose.
See more: frenkel-langlands-loop-groups, §10.4, prose.
See more: frenkel-lectures-langlands-cft, §9.7, p. 117, prose.
Catalogue: rt-def-iwahori-subgroup-3. -/
def ArcGroup.evalZero (R : Type*) [CommRing R] [Algebra k R] : ArcGroup k H R →* Points k H R :=
  pointsMap k H
    { PowerSeries.constantCoeff (R := R) with
      commutes' := fun r => by simp [PowerSeries.algebraMap_apply] }

/-- The Iwahori subgroup of the arc group `G(R[[t]])`: the preimage of `B(R)` (the image of the
`R`-points of `B` under `q`) under reduction `G(R[[t]]) → G(R)`, `t ↦ 0`. Informally, for `B` a
Borel subgroup this is the Iwahori subgroup.
See more: frenkel-gaitsgory-local-geometric-langlands, §0.7, prose.
See more: frenkel-langlands-loop-groups, §10.4, prose.
See more: frenkel-lectures-langlands-cft, §9.7, p. 117, prose.
Catalogue: rt-def-iwahori-subgroup-3. -/
def iwahoriSubgroup (q : H →ₐc[k] HB) (R : Type*) [CommRing R] [Algebra k R] :
    Subgroup (ArcGroup k H R) :=
  (Points.comap k q R).range.comap (ArcGroup.evalZero k H R)

/-- The affine flag variety `Fl(R) = G(R((t)))/I(R)`, the left coset space of the Iwahori
subgroup (the quotient prestack: the cosets at each `R`, not sheafified).
The map `q` is free: that `B` is a Borel subgroup is not tied here (no Borel predicate on maps
of Hopf algebras), and `q = id` gives the affine Grassmannian.
See more: frenkel-gaitsgory-local-geometric-langlands, §0.8, unnumbered.
See more: beilinson-drinfeld-hitchin, §7.15.1, unnumbered.
See more: gaitsgory-recent-progress-bourbaki, §4.1.3(ii).
See more: ben-zvi-nadler-betti, §4.5, unnumbered.
See more: bezrukavnikov-two-realizations-affine-hecke, §1.2.1, unnumbered.
See more: amrw-koszul-tilting, §7.1, unnumbered (prose).
See more: zhu-intro-affine-grassmannians, Remark 1.2.10.
See more: clay-harmonic-analysis-trace-formula, §2.2, unnumbered.
Catalogue: rt-def-affine-flag-variety-4. -/
abbrev AffineFlag (q : H →ₐc[k] HB) (R : Type*) [CommRing R] [Algebra k R] :=
  LoopGroup k H R ⧸ (iwahoriSubgroup k H q R).map (ArcGroup.toLoopGroup k H R)

/-- A central extension `1 → kˣ → E → G(k((t))) → 1` with a splitting `s` over `G(k[[t]])`, on
`k`-points: the interface of Beilinson–Drinfeld's `G(K)♮` (with `G_m(k) = kˣ`) and its
splitting over `G(O)`; any central extension split over `G(O)`, not pinned to BD's. The fields
do not fix the extension: the trivial extension `kˣ × G(k((t)))` satisfies them.
INFORMAL CONSEQUENCE: BD's `G(K)♮` is
the one that the adjoint action of `G(K)` on the Tate space `g(K)` yields (Lie cocycle
`φ, ψ ↦ Res(dφ, ψ)` with `(a, b) = Tr(ad a · ad b)`), and their `s` comes from the c-lattice
`g(O)`; neither is constructed here (no determinant lines of c-lattices, no ind-schemes).
See more: beilinson-drinfeld-hitchin, §7.15.1, unnumbered.
Catalogue: rt-con-preimages-borel-subgroup-g-g-extended-cartan-group-h. -/
structure LoopGroup.CentralExtension (E : Type*) [Group E] where
  /-- The projection `G(K)♮ → G(K)`. -/
  proj : E →* LoopGroup k H k
  proj_surjective : Function.Surjective proj
  /-- The central `G_m ⊆ G(K)♮`. -/
  central : kˣ →* E
  central_injective : Function.Injective central
  range_central : central.range = proj.ker
  central_mem_center : ∀ z, central z ∈ Subgroup.center E
  /-- The splitting `s : G(O) → G(O)♮ ⊆ G(K)♮`. -/
  splitting : ArcGroup k H k →* E
  proj_comp_splitting : proj.comp splitting = ArcGroup.toLoopGroup k H k

namespace LoopGroup.CentralExtension

variable {k H} {E : Type*} [Group E] (ext : LoopGroup.CentralExtension k H E)
  (qN : H →ₐc[k] HN) (qB : H →ₐc[k] HB)

/-- `B† ⊆ G(K)♮`, the preimage of `B+ = I ⊆ G(O) ⊆ G(K)` (`B+` the preimage of `B` under
`G(O) → G`).
See more: beilinson-drinfeld-hitchin, §7.15.1, unnumbered.
Catalogue: rt-con-preimages-borel-subgroup-g-g-extended-cartan-group-h. -/
def extendedIwahori : Subgroup E :=
  ((iwahoriSubgroup k H qB k).map (ArcGroup.toLoopGroup k H k)).comap ext.proj

/-- The lift `s(N+) ⊆ G(K)♮` of `N+`, the preimage of `N` under `G(O) → G`, on `k`-points
only (not the group subscheme of the ind-scheme). The lift is `s(N+)` by the choice of the
splitting `s` in the datum; BD's section of `N+` is unique, which is not stated here.
See more: beilinson-drinfeld-hitchin, §7.15.1, unnumbered.
Catalogue: rt-con-preimages-borel-subgroup-g-g-extended-cartan-group-h. -/
def liftedUnipotent : Subgroup E :=
  (iwahoriSubgroup k H qN k).map ext.splitting

/-- The extended Cartan group `H♮ = B†/N+` (a group once `N+` is normal in `B†`).
See more: beilinson-drinfeld-hitchin, §7.15.1, unnumbered.
Catalogue: rt-con-preimages-borel-subgroup-g-g-extended-cartan-group-h. -/
abbrev ExtendedCartan :=
  ↥(ext.extendedIwahori qB) ⧸ (ext.liftedUnipotent qN).subgroupOf (ext.extendedIwahori qB)

/-- The space `X† = G(K)♮/N+`, with its left `G(K)♮`-action.
See more: beilinson-drinfeld-hitchin, §7.15.1, unnumbered.
Catalogue: rt-con-h-torsor-x-affine-flag-space. -/
abbrev XDagger := E ⧸ ext.liftedUnipotent qN

/-- The left action `h♮ · x† = x† h♮⁻¹` of `H♮` on `X†`: `[b] • [e] = [e b⁻¹]`.
It is an action on `k`-points only, no morphism of ind-schemes or group schemes.
INFORMAL CONSEQUENCE: `ext` is any central extension split over `G(O)`, whereas BD's is the
Tate extension with cocycle `Res(dφ, ψ)` for the Killing form.
INFORMAL CONSEQUENCE: `N` is not forced to be the radical of `B`: the two instance
arguments hold when `N(k) ⊆ B(k)` and `B(k)` normalises `N(k)`, as for the radical of a Borel,
but also for `qN = qB`, where `H♮` is the image of `kˣ` and the action is not BD's `H♮`-action.
See more: beilinson-drinfeld-hitchin, §7.15.1, unnumbered.
Catalogue: rt-con-h-torsor-x-affine-flag-space. -/
instance [hle : Fact (ext.liftedUnipotent qN ≤ ext.extendedIwahori qB)]
    [hN : ((ext.liftedUnipotent qN).subgroupOf (ext.extendedIwahori qB)).Normal] :
    MulAction (ext.ExtendedCartan qN qB) (ext.XDagger qN) :=
  let N := ext.liftedUnipotent qN
  have hB : ext.extendedIwahori qB ≤ Subgroup.normalizer (N : Set E) :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hle.out).mp hN
  let φ : ↥(ext.extendedIwahori qB) →* ↥(Subgroup.normalizer (N : Set E)).op :=
    { toFun := fun b => ⟨MulOpposite.op (b : E)⁻¹, Subgroup.mem_op.mpr (inv_mem (hB b.2))⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by simp) }
  MulAction.compHom _ <| QuotientGroup.lift _ ((MulAction.toPermHom _ (E ⧸ N)).comp φ)
    fun n hn => (MonoidHom.mem_ker).mpr <| Equiv.ext fun x => by
      induction x using QuotientGroup.induction_on with
      | H e =>
        change (QuotientGroup.mk (e * (n : E)⁻¹) : E ⧸ N) = QuotientGroup.mk e
        exact QuotientGroup.eq.mpr (by simpa using Subgroup.mem_subgroupOf.mp hn)

/-- The projection `p : X† → X = G(K)/B+`, `x† N+ ↦ π(x†) B+`, defined when `π(N+)` fixes the
base point of `X` (which holds when `N ⊆ B`). On `k`-points, for any `ext`, not only BD's.
See more: beilinson-drinfeld-hitchin, §7.15.1, unnumbered.
Catalogue: rt-con-h-torsor-x-affine-flag-space. -/
def XDagger.proj
    (h : ∀ n ∈ ext.liftedUnipotent qN,
      (QuotientGroup.mk (ext.proj n) : AffineFlag k H qB k) = QuotientGroup.mk 1) :
    ext.XDagger qN → AffineFlag k H qB k :=
  Quotient.map' ext.proj fun a b hab => by
    rw [QuotientGroup.leftRel_apply] at hab ⊢
    simpa using QuotientGroup.eq.mp (h _ hab).symm

end LoopGroup.CentralExtension

end AlgebraicGeometry
