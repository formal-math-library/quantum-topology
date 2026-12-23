/-
Tests for the stable locus and the sheaf of algebras on a multiplicative quiver variety.
-/
import Canon.Lemmas.Supplements.QuantumQuiver.LocusCompatible
import Canon.Lemmas.Supplements.QuantumQuiver.StableLocus
import Canon.Lemmas.FurtherNotions.QuantumQuiver.WeightPieces
import Canon.Lemmas.ShortProofs.QuiverReduction.MomentChart
import Canon.Lemmas.ShortProofs.QuiverReductionTests.SheafAffine
import Canon.Lemmas.ShortProofs.QuiverSheaf.ReductionSheafUnique
import Canon.QuantumGroup.QuantumQuiver.Reduction.Sheaf
import Canon.QuantumGroup.QuantumQuiver.Reduction.Variety.Sanity

/-!
# Tests for the sheaf of algebras on a multiplicative quiver variety

The functions on `D(f)` are the fractions `r / f ^ k`.  The sets `D(f)` form a basis, `D(1)` is
everything and `D(f g)` the intersection of `D(f)` and `D(g)`.  The point of a representation of the
fibre lies in the stable locus exactly when the representation is stable, and without stable
representations this locus is empty.  Values: everything for a loop on a line and `θ = 0` and for an
arrow between lines and `θ = (1, -1)`; for an arrow and `θ = 0` nothing over one and everything over
other scalars; for two arrows over one a proper part.  With pairs of invertible matrices at the
loops, as in Theorem 5.21(2), one gets an open part of the variety with the same stable points.

Every quiver has a sheaf of algebras, unique up to an isomorphism over the structure sheaf and
quasi-coherent.  For `θ = 0` its global sections are the invariants of `D_q / I_q`.  For a loop on a
line these are all of `D_q`, a quantum torus, at `ξ = q²`, and zero at other scalars; so the
structure sheaf is none, and neither is the sheaf of the opposite algebras.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace QuantumGroup.SheafSanity

open SourceTargetQuiver ShortProofs ShortProofs.QuiverReductionTests ShortProofs.QuiverSections

section Basic

variable {Q : SourceTargetQuiver.{0, 0}} {d : Q.I₀ → ℕ} {Z : Type} [CommRing Z] [Algebra ℂ Z]
  {σ : GlModuleAlgebra d Z} {I : Ideal Z} {θ : Q.I₀ → ℤ}

/-- The functions on `D(f)` are the degree zero part of `S[f⁻¹]`, `r / f ^ k` going to that
fraction. -/
theorem functions_basicLocus {m : ℕ} (hm : 0 < m) (f : σ.semiInvariants I θ m) :
    ∃ τ : Γ(Proj (σ.semiInvariantGrading I θ), basicLocus f) ≃+* σ.sections I θ f,
      ∀ k r, (τ (fractionFunction f k r) : Localization.Away (Ideal.Quotient.mk I f.1)) *
          algebraMap _ _ (Ideal.Quotient.mk I f.1) ^ k =
        algebraMap _ _ (Ideal.Quotient.mk I r.1) :=
  ShortProofs.QuiverSheaf.exists_functionsEquiv f hm

/-- A basic open set is empty exactly when its function vanishes at every point of the fibre. -/
theorem basicLocus_empty_iff [Algebra.FiniteType ℂ Z] {m : ℕ} (hm : 0 < m)
    (f : σ.semiInvariants I θ m) :
    basicLocus f = ⊥ ↔ ∀ x : Z →ₐ[ℂ] ℂ, (∀ z ∈ I, x z = 0) → x f = 0 :=
  basicLocus_eq_bot_iff hm f

/-- The basic open set of a product is the intersection, also when a factor has degree zero. -/
theorem basicLocus_mul {m n : ℕ} (f : σ.semiInvariants I θ m) (g : σ.semiInvariants I θ n) :
    basicLocus (⟨f.1 * g.1, σ.mul_semiInvariant I θ f.2 g.2⟩ : σ.semiInvariants I θ (m + n)) =
      basicLocus f ⊓ basicLocus g := by
  rw [basicLocus, ← QuiverReduction.homogeneous_mul, Proj.basicOpen_mul]

end Basic

section Stable

variable {Q : SourceTargetQuiver.{0, 0}} [DecidableEq Q.I₀] [Fintype Q.I₀] [Fintype Q.I₁]
  [LinearOrder Q.I₁] {d : Q.I₀ → ℕ} {g : Q.I₀ → ℂ} {θ : Q.I₀ → ℤ}

/-- The point `P` of a representation of the fibre, which lies in `D(f)` exactly when `f` does not
vanish at the representation, is in the stable locus exactly when the representation is stable. -/
theorem mem_stableLocus_iff {x : FramedLocusRing ℂ Q d →ₐ[ℂ] ℂ}
    (hx : ∀ z ∈ FramedLocusRing.fibreIdeal ℂ Q d g, x z = 0)
    {P : multiplicativeQuiverVariety Q d g θ} (hP : ∀ (m : ℕ) (f : (FramedLocusRing.action
      Q d).semiInvariants (FramedLocusRing.fibreIdeal ℂ Q d g) θ m), P ∈ basicLocus f ↔ x f ≠ 0) :
    P ∈ stableLocus Q d g θ ↔ FramedLocusRing.IsStablePoint θ x := by
  obtain ⟨m, hm, f, hf, hxf⟩ := (VarietySanity.existsUnique_isPointOf_iff hx).1
    ⟨P, hP, fun _ h => VarietySanity.IsPointOf.unique h hP⟩
  rw [VarietySanity.IsPointOf.unique hP (VarietySanity.isPointOf_pointOf hx hm ⟨f, hf⟩ hxf)]
  exact pointOf_mem_locus_iff x hx hm ⟨f, hf⟩ hxf

/-- A basic open set lies in the stable locus exactly when its function vanishes at the points of
the fibre that are not stable. -/
theorem basicLocus_le_stableLocus_iff {m : ℕ} (hm : 0 < m)
    (f : (FramedLocusRing.action Q d).semiInvariants (FramedLocusRing.fibreIdeal ℂ Q d g) θ m) :
    basicLocus f ≤ stableLocus Q d g θ ↔ ∀ x : FramedLocusRing ℂ Q d →ₐ[ℂ] ℂ,
      (∀ z ∈ FramedLocusRing.fibreIdeal ℂ Q d g, x z = 0) → x f ≠ 0 →
        FramedLocusRing.IsStablePoint θ x :=
  ⟨fun h x hx hf => (pointOf_mem_locus_iff x hx hm f hf).1
      (h ((pointOf_mem_basicLocus_iff x hx hm f hf f).2 hf)),
    fun h => le_iSup_of_le m (le_iSup_of_le f (le_iSup_of_le hm (le_iSup_of_le h le_rfl)))⟩

/-- **The stable locus is empty exactly when no representation of the fibre is stable.** -/
theorem stableLocus_eq_bot_iff :
    stableLocus Q d g θ = ⊥ ↔ ∀ x : FramedLocusRing ℂ Q d →ₐ[ℂ] ℂ,
      (∀ z ∈ FramedLocusRing.fibreIdeal ℂ Q d g, x z = 0) →
        ¬ FramedLocusRing.IsStablePoint θ x := by
  refine ⟨fun h x hx hs => ?_, fun h => ?_⟩
  · obtain ⟨m, hm, f, hf, hxf, -⟩ := QuiverStability.exists_locus_semiInvariant _ θ x hs
    exact h.le ((pointOf_mem_locus_iff x hx hm ⟨f, hf⟩ hxf).2 hs)
  · exact bot_unique (iSup_le fun m => iSup_le fun f => iSup_le fun hm => iSup_le fun hf =>
      ((basicLocus_eq_bot_iff hm f).2 fun x hx => by_contra fun hne => h x hx (hf x hx hne)).le)

/-- **The stable locus is everything exactly when all representations of the fibre with a point in
the variety are stable.** -/
theorem stableLocus_eq_top_iff :
    stableLocus Q d g θ = ⊤ ↔ ∀ x : FramedLocusRing ℂ Q d →ₐ[ℂ] ℂ,
      (∀ z ∈ FramedLocusRing.fibreIdeal ℂ Q d g, x z = 0) → (∃ m, 0 < m ∧
        ∃ f ∈ (FramedLocusRing.action Q d).semiInvariants (FramedLocusRing.fibreIdeal ℂ Q d g) θ m,
          x f ≠ 0) → FramedLocusRing.IsStablePoint θ x := by
  refine ⟨fun h x hx ⟨m, hm, f, hf, hxf⟩ => ?_, fun h => top_unique fun P _ => ?_⟩
  · exact (pointOf_mem_locus_iff x hx hm ⟨f, hf⟩ hxf).1 (h ▸ trivial)
  · obtain ⟨n, t, hn, ht, hP, -⟩ := QuiverSheaf.exists_basicOpen_le (U := ⊤) (x := P) trivial
    obtain ⟨f, rfl⟩ := QuiverReduction.exists_eq_homogeneous ht
    exact (basicLocus_le_stableLocus_iff hn f).2 (fun x hx hf => h x hx ⟨n, hn, f, f.2, hf⟩) hP

end Stable

section Values

open VarietySanity (arrows lineX lineY lineClass)

variable {n : ℕ}

/-- For `n` arrows between lines and `θ = 0` a representation is stable exactly when neither all the
arrows nor all their reverses are zero. -/
theorem lines_stable_iff (x : FramedLocusRing ℂ (arrows n) (fun _ => 1) →ₐ[ℂ] ℂ) :
    FramedLocusRing.IsStablePoint (0 : Fin 2 → ℤ) x ↔
      (∃ e, x (lineX e) ≠ 0) ∧ ∃ e, x (lineY e) ≠ 0 := by
  have hM : ∀ a (u : Fin 1 → ℂ), Matrix.vecMul u ((FramedLocusRing.gen ℂ (arrows n)
      (fun _ => 1) a).map x) = fun _ => u 0 * x (FramedLocusRing.gen ℂ (arrows n)
        (fun _ => 1) a (0 : Fin 1) (0 : Fin 1)) := fun a u => funext fun j => by
    obtain rfl : j = (0 : Fin 1) := @Subsingleton.elim (Fin 1) _ j 0
    simp [Matrix.vecMul, dotProduct]
  have hne : ∀ w : Fin 2, ¬ ((∀ v : Fin 2, (if v = w then ⊤ else ⊥ : Submodule ℂ (Fin 1 → ℂ)) = ⊥) ∨
      ∀ v : Fin 2, (if v = w then ⊤ else ⊥ : Submodule ℂ (Fin 1 → ℂ)) = ⊤) := fun w h => by
    rcases h with h | h
    · simpa using h w
    · have := h (w + 1)
      simp at this
  refine (HamiltonianLocusSanity.stable_zero_iff (Q := arrows n) x).trans
    ⟨fun ⟨_, h⟩ => ⟨?_, ?_⟩, fun ⟨⟨e, he⟩, e', he'⟩ => ⟨⟨(0 : Fin 2), one_ne_zero⟩, fun U hU => ?_⟩⟩
  · by_contra! h0
    refine hne 0 (h (fun v => if v = (0 : Fin 2) then ⊤ else ⊥) ?_)
    rintro (a | a) u hu
    · simp [hM, h0]
      rfl
    · simp
  · by_contra! h0
    refine hne 1 (h (fun v => if v = (1 : Fin 2) then ⊤ else ⊥) ?_)
    rintro (a | a) u hu
    · simp
    · simp [hM, h0]
      rfl
  · have key : ∀ a, x (FramedLocusRing.gen ℂ (arrows n) (fun _ => 1) a (0 : Fin 1)
        (0 : Fin 1)) ≠ 0 → U ((arrows n).doubledSource a) = ⊤ →
        U ((arrows n).doubledTarget a) = ⊤ := fun a ha h => by
      refine (HamiltonianLocusSanity.line_subspace _).resolve_left fun hb => ha ?_
      have h1 := hU a (fun _ => 1) (h ▸ Submodule.mem_top)
      rw [hM, hb, Submodule.mem_bot] at h1
      simpa using congrFun h1 (0 : Fin 1)
    have h0 := key (.inl e) he
    have h1 := key (.inr e') he'
    rcases HamiltonianLocusSanity.line_subspace (U (0 : Fin 2)) with h | h <;>
      rcases HamiltonianLocusSanity.line_subspace (U (1 : Fin 2)) with h' | h'
    · exact Or.inl (Fin.forall_fin_two.2 ⟨h, h'⟩)
    · exact Or.inr (Fin.forall_fin_two.2 ⟨h1 h', h'⟩)
    · exact Or.inr (Fin.forall_fin_two.2 ⟨h, h0 h⟩)
    · exact Or.inr (Fin.forall_fin_two.2 ⟨h, h'⟩)

/-- For a loop on a line and `θ = 0` all points of the variety are stable. -/
theorem loop_stableLocus (g : Fin 1 → ℂ) :
    stableLocus oneLoop (fun _ => 1) g (0 : Fin 1 → ℤ) = ⊤ :=
  (stableLocus_eq_top_iff (Q := oneLoop)).2 fun x _ _ =>
    (HamiltonianLocusSanity.loop_stable_iff _ x).2 rfl

variable {g : Fin 2 → ℂ}

/-- For an arrow between lines and `θ = (1, -1)` too. -/
theorem arrow_stableLocus (hg : g 0 * g 1 = 1) :
    stableLocus oneArrow (fun _ => 1) g (![1, -1] : Fin 2 → ℤ) = ⊤ :=
  (stableLocus_eq_top_iff (Q := oneArrow)).2 fun x hx ⟨m, hm, f, hf, hxf⟩ =>
    (HamiltonianLocusSanity.arrow_stable_iff x).2 fun h0 => hxf (by
      obtain ⟨c, hc⟩ := arrow_semiInvariants (left_ne_zero_of_mul_eq_one hg) m hf
      have h := hx _ hc
      rw [map_sub, map_smul, map_pow, sub_eq_zero] at h
      rw [h]
      refine smul_eq_zero_of_right _ ?_
      exact (congrArg (· ^ m) h0).trans (zero_pow hm.ne'))

/-- For an arrow between lines and `θ = 0` the stable locus is empty over one, though the variety is
not, and everything over other scalars. -/
theorem arrow_stableLocus_zero (hg : g 0 * g 1 = 1) :
    stableLocus oneArrow (fun _ => 1) g (0 : Fin 2 → ℤ) = if g 0 = 1 then ⊥ else ⊤ := by
  have key : ∀ x : LocusArrow →ₐ[ℂ] ℂ,
      (∀ z ∈ FramedLocusRing.fibreIdeal ℂ oneArrow (fun _ => 1) g, x z = 0) →
        (FramedLocusRing.IsStablePoint (0 : Fin 2 → ℤ) x ↔ g 0 ≠ 1) := fun x hx => by
    have h := (VarietySanity.arrow_fibre_iff hg x).1 hx
    have h' : FramedLocusRing.IsStablePoint (0 : Fin 2 → ℤ) x ↔
        x arrowCoord ≠ 0 ∧ x arrowReverse ≠ 0 :=
      (lines_stable_iff (n := 1) x).trans (and_congr Fin.exists_fin_one Fin.exists_fin_one)
    rw [h', ← h, ← mul_ne_zero_iff, ne_eq, ne_eq, add_eq_left]
  split_ifs with h
  · exact (stableLocus_eq_bot_iff (Q := oneArrow)).2 fun x hx hs => (key x hx).1 hs h
  · exact (stableLocus_eq_top_iff (Q := oneArrow)).2 fun x hx _ => (key x hx).2 h

/-- For two arrows between lines over one and `θ = 0` it is neither. -/
theorem two_arrows_stableLocus :
    stableLocus (arrows 2) (fun _ => 1) 1 (0 : Fin 2 → ℤ) ≠ ⊥ ∧
      stableLocus (arrows 2) (fun _ => 1) 1 (0 : Fin 2 → ℤ) ≠ ⊤ := by
  have hex : ∀ a b : Fin 2 → ℂ, (∀ e, a e * b e = 0) →
      ∃ x : FramedLocusRing ℂ (arrows 2) (fun _ => 1) →ₐ[ℂ] ℂ,
        (∀ e, x (lineX e) = a e) ∧ (∀ e, x (lineY e) = b e) ∧
          ∀ z ∈ FramedLocusRing.fibreIdeal ℂ (arrows 2) (fun _ => 1) 1, x z = 0 := fun a b hab => by
    obtain ⟨x, h, h', hI⟩ := exists_fibrePoint (Q := arrows 2) (d := fun _ => 1) (B := ℂ)
      (fun e => Matrix.of fun _ _ => a e) (fun e => Matrix.of fun _ _ => b e)
      (fun e => Matrix.ext fun _ _ => by simpa [Matrix.mul_apply] using hab e)
      (fun e => Matrix.ext fun _ _ => by simpa [Matrix.mul_apply, mul_comm] using hab e)
    exact ⟨x, fun e => h e (0 : Fin 1) (0 : Fin 1), fun e => h' e (0 : Fin 1) (0 : Fin 1), hI⟩
  constructor <;> intro h
  · obtain ⟨x, ha, hb, hx⟩ := hex ![1, 0] ![0, 1] (by simp [Fin.forall_fin_two])
    exact (stableLocus_eq_bot_iff (Q := arrows 2)).1 h x hx
      ((lines_stable_iff x).2 ⟨⟨0, by simp [ha]⟩, 1, by simp [hb]⟩)
  · obtain ⟨x, ha, hb, hx⟩ := hex 0 0 (by simp)
    obtain ⟨⟨e, he⟩, -⟩ := (lines_stable_iff x).1
      ((stableLocus_eq_top_iff (Q := arrows 2)).1 h x hx ⟨1, one_pos, 1,
        ShortProofs.QuiverReduction.one_semiInvariant_zero _ _ 1, by simp⟩)
    exact he (ha e)

/-- For two arrows `x`, `y` between lines over one and `θ = (1, -1)` the locus `D(x)` is neither
empty nor everything. -/
theorem two_arrows_basicLocus (e : Fin 2) :
    basicLocus (lineClass e) ≠ ⊥ ∧ basicLocus (lineClass e) ≠ ⊤ := by
  have hex : ∀ i : Fin 2, ∃ x : FramedLocusRing ℂ (arrows 2) (fun _ => 1) →ₐ[ℂ] ℂ,
      (∀ z ∈ FramedLocusRing.fibreIdeal ℂ (arrows 2) (fun _ => 1) 1, x z = 0) ∧
        ∀ j, x (lineX j) = if j = i then 1 else 0 := fun i => by
    obtain ⟨x, h, -, hI⟩ := exists_representation (Q := arrows 2) (d := fun _ => 1) (B := ℂ)
      (fun j => Matrix.of fun _ _ => if j = i then 1 else 0)
    exact ⟨x, hI, fun j => h j (0 : Fin 1) (0 : Fin 1)⟩
  constructor <;> intro h
  · obtain ⟨x, hI, hx⟩ := hex e
    simpa [hx] using (basicLocus_empty_iff one_pos (lineClass e)).1 h x hI
  · obtain ⟨x, hI, hx⟩ := hex (e + 1)
    have h1 : x (lineX (e + 1)) ≠ 0 := by simp [hx]
    have h2 := (pointOf_mem_basicLocus_iff x hI one_pos (lineClass (e + 1)) h1
      (lineClass e)).1 (h ▸ trivial)
    simp [hx] at h2

end Values

section Sheaf

variable {Q : SourceTargetQuiver.{0, 0}} [DecidableEq Q.I₀] [Fintype Q.I₀] [Fintype Q.I₁]
  [LinearOrder Q.I₁] {d : Q.I₀ → ℕ} {q : ℂˣ} {ℓ : ℕ} {ξ : Q.I₀ → ℂˣ} {θ : Q.I₀ → ℤ}
  {hℓ : Odd ℓ} {hℓ1 : 1 < ℓ} {hq : IsPrimitiveRoot (q : ℂ) ℓ}

variable (Q d ℓ ξ θ) in
/-- The variety that carries the sheaf. -/
abbrev PowerVariety : Scheme := multiplicativeQuiverVariety Q d (fun v => (ξ v : ℂ) ^ ℓ) θ

variable (Q d ℓ ξ θ) in
/-- The semi-invariants that give the elements of degree `m` of its graded algebra. -/
abbrev PowerSemiInvariants (m : ℕ) : Set (FramedLocusRing ℂ Q d) :=
  (FramedLocusRing.action Q d).semiInvariants
    (FramedLocusRing.fibreIdeal ℂ Q d fun v => (ξ v : ℂ) ^ ℓ) θ m

/-- Sheaves of rings on a scheme. -/
abbrev RingSheaf (X : Scheme.{0}) := TopCat.Sheaf RingCat.{0} X

variable (hℓ hℓ1 hq) in
/-- `A` is the sheaf `A^θ_ξ(Q, d)`, with quantum Frobenius filled in. -/
def IsFrobeniusSheaf (A : RingSheaf (PowerVariety Q d ℓ ξ θ))
    (ι : (PowerVariety Q d ℓ ξ θ).ringCatSheaf ⟶ A) : Prop :=
  ∃ (hμ : IntertwinesMomentMaps hℓ hℓ1 hq (Supplements.locusFrobenius_comm hℓ hℓ1 hq)
    (Supplements.locusFrobenius_injective hℓ hℓ1 hq)) (hS : _), IsReductionSheaf hμ hS A ι

omit [Fintype Q.I₀] in
/-- No other map takes the place of quantum Frobenius. -/
theorem isReductionSheaf_iff_isFrobeniusSheaf
    {Fr : FramedLocusRing ℂ Q d →ₐ[ℂ] DetLocalizedQuantumQuiverAlgebra q Q d}
    {hFr : ∀ z a, Fr z * a = a * Fr z} {hi : Function.Injective Fr}
    (hμ : IntertwinesMomentMaps hℓ hℓ1 hq hFr hi)
    (hS : ∀ m, ∀ z ∈ PowerSemiInvariants Q d ℓ ξ θ m, Fr z ∈ QuantumGlModuleAlgebra.semiInvariants
      (DetLocalizedQuantumQuiverAlgebra.isStandardAction_action Q d q) hℓ hℓ1 hq ξ θ m)
    {A : RingSheaf (PowerVariety Q d ℓ ξ θ)} {ι : (PowerVariety Q d ℓ ξ θ).ringCatSheaf ⟶ A} :
    IsReductionSheaf hμ hS A ι ↔
      Fr = Supplements.locusFrobenius Q d hℓ hℓ1 hq ∧ IsFrobeniusSheaf hℓ hℓ1 hq A ι := by
  constructor
  · intro h
    obtain rfl := h.1
    exact ⟨rfl, hμ, hS, h⟩
  · rintro ⟨rfl, _, _, h⟩
    exact h

variable (hℓ hℓ1 hq ξ θ) in
/-- **The sheaf exists and is unique** up to an isomorphism over the structure sheaf. -/
theorem reductionSheaf_exists_unique :
    ∃ (A : RingSheaf (PowerVariety Q d ℓ ξ θ))
      (ι : (PowerVariety Q d ℓ ξ θ).ringCatSheaf ⟶ A), IsFrobeniusSheaf hℓ hℓ1 hq A ι ∧
      ∀ A' ι', IsFrobeniusSheaf hℓ hℓ1 hq A' ι' → ∃ φ : A ≅ A', ι ≫ φ.hom = ι' := by
  have H := Supplements.reductionCompatible_locusFrobenius (d := d) hℓ hℓ1 hq ξ θ
  have h := QuiverSheaf.isReductionSheaf_gradedSheaf H
  exact ⟨_, _, ⟨Supplements.intertwinesMomentMaps_locusFrobenius hℓ hℓ1 hq, H.semi,
    Supplements.isReductionSheaf_iff.2 ⟨rfl, h⟩⟩, fun _ _ ⟨_, _, h'⟩ =>
    QuiverSheaf.exists_iso_of_isReductionSheaf H h (Supplements.isReductionSheaf_iff.1 h').2⟩

/-- It is quasi-coherent: over an affine open set its restriction to `D(g)` inverts `g` and nothing
else. -/
theorem reductionSheaf_quasiCoherent {A : RingSheaf (PowerVariety Q d ℓ ξ θ)}
    {ι : (PowerVariety Q d ℓ ξ θ).ringCatSheaf ⟶ A} (hA : IsFrobeniusSheaf hℓ hℓ1 hq A ι)
    {U : (PowerVariety Q d ℓ ξ θ).Opens} (hU : IsAffineOpen U) (g : Γ(PowerVariety Q d ℓ ξ θ, U)) :
    let c : A.presheaf.obj (op U) := ι.hom.app (op U) g
    let res := (A.presheaf.map (homOfLE ((PowerVariety Q d ℓ ξ θ).basicOpen_le g)).op).hom
    IsUnit (res c) ∧ (∀ y, ∃ a n, res a = res (c ^ n) * y) ∧
      ∀ a, res a = 0 → ∃ n, c ^ n * a = 0 :=
  QuiverSheaf.invertsOn_of_isReductionSheaf
    (Supplements.reductionCompatible_locusFrobenius hℓ hℓ1 hq ξ θ)
    (Supplements.isReductionSheaf_iff.1 hA.2.2).2 ⟨U, hU⟩ g

/-- **There is one on every multiplicative quiver variety**: the conditions on `Fr` hold for quantum
Frobenius. -/
theorem variety_reductionSheaf (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ) :
    ∃ (Fr : FramedLocusRing ℂ Q d →ₐ[ℂ] DetLocalizedQuantumQuiverAlgebra q Q d)
      (hFr : ∀ z a, Fr z * a = a * Fr z) (hi : Function.Injective Fr)
      (hμ : IntertwinesMomentMaps hℓ hℓ1 hq hFr hi), ∀ (ξ : Q.I₀ → ℂˣ) (θ : Q.I₀ → ℤ),
        ∃ (hS : ∀ m, ∀ z ∈ (FramedLocusRing.action Q d).semiInvariants
            (FramedLocusRing.fibreIdeal ℂ Q d fun v => (ξ v : ℂ) ^ ℓ) θ m,
            Fr z ∈ QuantumGlModuleAlgebra.semiInvariants
              (DetLocalizedQuantumQuiverAlgebra.isStandardAction_action Q d q) hℓ hℓ1 hq ξ θ m)
          (A : TopCat.Sheaf RingCat (multiplicativeQuiverVariety Q d (fun v => (ξ v : ℂ) ^ ℓ) θ))
          (ι : (multiplicativeQuiverVariety Q d (fun v => (ξ v : ℂ) ^ ℓ) θ).ringCatSheaf ⟶ A),
          IsReductionSheaf hμ hS A ι := by
  refine ⟨_, _, _, Supplements.intertwinesMomentMaps_locusFrobenius hℓ hℓ1 hq, fun ξ θ => ?_⟩
  obtain ⟨A, ι, ⟨_, hS, h⟩, -⟩ := reductionSheaf_exists_unique (d := d) ξ θ hℓ hℓ1 hq
  exact ⟨hS, A, ι, h⟩

/-- **For `θ = 0` the sections on `D(1)` are the algebra of invariants of `D_q / I_q`**, in which a
function is its image under quantum Frobenius. -/
theorem sections_one {A : RingSheaf (PowerVariety Q d ℓ ξ 0)}
    {ι : (PowerVariety Q d ℓ ξ 0).ringCatSheaf ⟶ A} (hA : IsFrobeniusSheaf hℓ hℓ1 hq A ι)
    (f : PowerSemiInvariants Q d ℓ ξ 0 1) (hf : f.1 = 1) :
    ∃ (B : Subring (DetLocalizedQuantumQuiverAlgebra q Q d))
      (π : B →+* A.presheaf.obj (op (basicLocus f))),
      (B : Set (DetLocalizedQuantumQuiverAlgebra q Q d)) = QuantumGlModuleAlgebra.semiInvariants
        (DetLocalizedQuantumQuiverAlgebra.isStandardAction_action Q d q) hℓ hℓ1 hq ξ 0 0 ∧
      Function.Surjective π ∧ (∀ b, π b = 0 ↔ b.1 ∈ reductionIdeal q ξ) ∧
        ∀ (r : PowerSemiInvariants Q d ℓ ξ 0 (1 * 0)) (b : B),
          b.1 = Supplements.locusFrobenius Q d hℓ hℓ1 hq r →
          π b = ι.hom.app (op (basicLocus f)) (fractionFunction f 0 r) := by
  obtain ⟨-, -, e, hfrac, -⟩ := Supplements.isReductionSheaf_iff.1 hA.2.2
  obtain rfl : f = QuiverReduction.oneClass _ _ := Subtype.ext hf
  obtain ⟨B, π, hB, hπ, hker, hone⟩ := exists_invariantsHom
    (hFr := Supplements.locusFrobenius_comm hℓ hℓ1 hq)
    (Supplements.reductionCompatible_locusFrobenius (d := d) hℓ hℓ1 hq ξ 0)
  let f := QuiverReduction.oneClass (FramedLocusRing.action Q d)
    (FramedLocusRing.fibreIdeal ℂ Q d fun v => (ξ v : ℂ) ^ ℓ)
  let ε := (e 1 f one_pos).symm
  refine ⟨B, ε.toRingHom.comp π, hB, ε.surjective.comp hπ, fun b =>
    (map_eq_zero_iff ε ε.injective).trans (hker b), fun r b hb => ?_⟩
  refine (e 1 f one_pos).symm_apply_eq.2 (QuiverReduction.sections_ext _ _ _ _ ?_)
  have h1 := hone b
  rw [hb] at h1
  exact h1.trans (hfrac 1 one_pos f 0 r).symm

/-- So the global sections are this algebra, the quantised variety with trivial character. -/
theorem globalSections_zero {A : RingSheaf (PowerVariety Q d ℓ ξ 0)}
    {ι : (PowerVariety Q d ℓ ξ 0).ringCatSheaf ⟶ A} (hA : IsFrobeniusSheaf hℓ hℓ1 hq A ι) :
    ∃ (B : Subring (DetLocalizedQuantumQuiverAlgebra q Q d)) (π : B →+* A.presheaf.obj (op ⊤)),
      (B : Set (DetLocalizedQuantumQuiverAlgebra q Q d)) = QuantumGlModuleAlgebra.semiInvariants
        (DetLocalizedQuantumQuiverAlgebra.isStandardAction_action Q d q) hℓ hℓ1 hq ξ 0 0 ∧
      Function.Surjective π ∧ ∀ b, π b = 0 ↔ b.1 ∈ reductionIdeal q ξ := by
  obtain ⟨B, π, hB, hπ, hker, -⟩ := sections_one hA (QuiverReduction.oneClass _ _) rfl
  let τ := (A.presheaf.mapIso (eqToIso (congrArg op
    (QuiverReduction.basicOpen_oneClass (FramedLocusRing.action Q d)
      (FramedLocusRing.fibreIdeal ℂ Q d fun v => (ξ v : ℂ) ^ ℓ)).symm))).ringCatIsoToRingEquiv
  exact ⟨B, τ.symm.toRingHom.comp π, hB, τ.symm.surjective.comp hπ, fun b =>
    (map_eq_zero_iff τ.symm τ.symm.injective).trans (hker b)⟩

end Sheaf

section Loop

variable {q : ℂˣ} {ℓ : ℕ} (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ)

/-- The quantum algebra of a loop on a line. -/
abbrev LoopAlgebra (q : ℂˣ) := DetLocalizedQuantumQuiverAlgebra q oneLoop fun _ => 1

/-- For a loop on a line everything is invariant. -/
theorem loop_invariant (ξ : Fin 1 → ℂˣ) (a : LoopAlgebra q) :
    a ∈ QuantumGlModuleAlgebra.semiInvariants
      (DetLocalizedQuantumQuiverAlgebra.isStandardAction_action oneLoop (fun _ => 1) q) hℓ hℓ1 hq ξ
      (0 : Fin 1 → ℤ) 0 := by
  have hst := DetLocalizedQuantumQuiverAlgebra.isStandardAction_action oneLoop (fun _ => 1) q
  refine ⟨⟨a, ?_, by rw [sub_self]; exact zero_mem _⟩, fun v => ⟨fun μ => ?_, fun p => p.elim0⟩⟩
  · have h : ∀ δ, DetLocalizedQuantumQuiverAlgebra.degreePart oneLoop (fun _ => 1) q δ ≤
        DetLocalizedQuantumQuiverAlgebra.degreePart oneLoop (fun _ => 1) q
          (fun v => (ℓ : ℤ) * (0 : ℕ) * (0 : Fin 1 → ℤ) v * (1 : ℕ)) := fun δ =>
      Submodule.span_mono fun z ⟨l, _, hz⟩ => ⟨l, fun v => by
        have h0 : ∀ e, vertexDegree oneLoop (fun _ => 1) e v = 0 := fun e => by
          rcases e with ⟨e | e, _⟩ | e <;> simp [vertexDegree]
        simp [h0], hz⟩
    exact iSup_le h ((QuiverReduction.iSup_degreePart (Q := oneLoop)).ge Submodule.mem_top)
  · let ρ := (DetLocalizedQuantumQuiverAlgebra.action oneLoop (fun _ => 1) q).atVertex v
    let K := RestrictedUq.K (ReductiveDatum.gl 1).latticeDatum ℂ q μ
    let φ : LoopAlgebra q →ₐ[ℂ] LoopAlgebra q :=
      AlgHom.ofLinearMap (ρ.act K) ((ρ.act_one K).trans (by simp [K]))
        (FurtherNotions.QuantumQuiver.act_K_mul μ)
    have h : φ = AlgHom.id ℂ _ := DetLocalizedQuantumQuiverAlgebra.algHom_ext fun x i j => by
      refine (hst.act_K v x i j μ).trans ?_
      obtain rfl : i = j := @Subsingleton.elim (Fin 1) _ i j
      rcases x with e | e <;> simp [vertexWeight]
    exact (sub_eq_zero.2 (DFunLike.congr_fun h a)) ▸ zero_mem _

include hℓ hℓ1 hq in
/-- The two generators of a loop on a line do not commute. -/
theorem loop_not_commute : ∃ a b : LoopAlgebra q, a * b ≠ b * a := by
  let G := DetLocalizedQuantumQuiverAlgebra.gen q oneLoop fun _ => 1
  have hL := DetLocalizedQuantumQuiverAlgebra.isLocalizedFamily_gen (q := q) (Q := oneLoop)
    (d := fun _ => 1)
  set A := G (.inl 0) (0 : Fin 1) (0 : Fin 1) with hA₀
  set D := G (.inr 0) (0 : Fin 1) (0 : Fin 1) with hD₀
  refine ⟨A, D, fun e => ?_⟩
  have hAD : A * D = (q : ℂ) ^ 2 • (D * A) := by
    have h := congrFun (congrFun (hL.loop 0 rfl).da ((0 : Fin 1), (0 : Fin 1)))
      ((0 : Fin 1), (0 : Fin 1))
    simp [glRMatrix, Matrix.mul_apply, Fintype.sum_prod_type, Algebra.algebraMap_eq_smul_one,
      smul_smul] at h
    rw [pow_two]
    exact h.symm
  have hz : D * A = 0 := by
    have hu : IsUnit (algebraMap ℂ (LoopAlgebra q) ((q : ℂ) ^ 2 - 1)) :=
      (IsUnit.mk0 _ (sub_ne_zero.2 (hq.pow_ne_one_of_pos_of_lt two_ne_zero (by
        obtain ⟨k, rfl⟩ := hℓ
        omega)))).map _
    refine hu.mul_left_cancel ?_
    rw [mul_zero, map_sub, map_one, sub_mul, one_mul, sub_eq_zero, ← Algebra.smul_def]
    exact hAD.symm.trans e
  obtain ⟨w, hw⟩ : ∃ w, A * w = 1 := ⟨_, by
    simpa [Matrix.mul_apply, sourceFactor] using
      congrFun (congrFun (hL.source_mul 0) (0 : Fin 1)) (0 : Fin 1)⟩
  obtain ⟨u, hu⟩ : ∃ u, u * D = 1 := ⟨_, by
    simpa [Matrix.mul_apply, targetFactor] using
      congrFun (congrFun (hL.mul_target 0) (0 : Fin 1)) (0 : Fin 1)⟩
  have := MomentMapSanity.loop_nontrivial (k := ℂ) q
  refine one_ne_zero (α := LoopAlgebra q) ?_
  rw [← hu, ← mul_one D, ← hw, ← mul_assoc D, hz, zero_mul, mul_zero]

variable {hℓ hℓ1 hq} {ξ : Fin 1 → ℂˣ}

/-- **A loop on a line, `θ = 0`**: at `ξ = q²` the global sections are all of `D_q`, a quantum
torus, and at the other scalars they are zero, also where the variety is the same. -/
theorem loop_reductionSheaf {A : RingSheaf (PowerVariety oneLoop (fun _ => 1) ℓ ξ 0)}
    {ι : (PowerVariety oneLoop (fun _ => 1) ℓ ξ 0).ringCatSheaf ⟶ A}
    (hA : IsFrobeniusSheaf (Q := oneLoop) hℓ hℓ1 hq A ι) :
    (ξ 0 = q ^ 2 → Nonempty (LoopAlgebra q ≃+* A.presheaf.obj (op ⊤))) ∧
      (ξ 0 ≠ q ^ 2 → Subsingleton (A.presheaf.obj (op ⊤))) := by
  obtain ⟨B, π, hB, hπ, hker⟩ := globalSections_zero (Q := oneLoop) hA
  obtain rfl : B = ⊤ := top_unique fun a _ => hB.ge (loop_invariant hℓ hℓ1 hq ξ a)
  have hξ : ξ = fun _ => ξ 0 := funext fun v => congrArg ξ (Subsingleton.elim v 0)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h0 : reductionIdeal (Q := oneLoop) (d := fun _ => 1) q ξ = ⊥ := by
      rw [hξ, h]
      simpa [reductionIdeal] using MomentMapSanity.loop_ideal_bot (k := ℂ) q
    refine ⟨Subring.topEquiv.symm.trans (RingEquiv.ofBijective π
      ⟨(injective_iff_map_eq_zero π).2 fun b hb => ?_, hπ⟩)⟩
    have h1 := (hker b).1 hb
    rw [h0, Submodule.mem_bot] at h1
    exact Subtype.ext h1
  · have h0 : reductionIdeal (Q := oneLoop) (d := fun _ => 1) q ξ = ⊤ := by
      rw [hξ]
      exact MomentMapSanity.loop_ideal_top q _ (sub_ne_zero.2 fun e =>
        h (Units.ext (by simpa using e.symm))).isUnit
    refine subsingleton_of_forall_eq 0 fun s => ?_
    obtain ⟨b, rfl⟩ := hπ s
    exact (hker b).2 (h0 ▸ Submodule.mem_top)

/-- So the structure sheaf is none, unless the variety is empty. -/
theorem loop_not_structureSheaf (h : Nonempty (PowerVariety oneLoop (fun _ => 1) ℓ ξ 0))
    (ι : (PowerVariety oneLoop (fun _ => 1) ℓ ξ 0).ringCatSheaf ⟶
      (PowerVariety oneLoop (fun _ => 1) ℓ ξ 0).ringCatSheaf) :
    ¬ IsFrobeniusSheaf (Q := oneLoop) hℓ hℓ1 hq
      (PowerVariety oneLoop (fun _ => 1) ℓ ξ 0).ringCatSheaf ι := fun hA => by
  let X := PowerVariety oneLoop (fun _ => 1) ℓ ξ 0
  obtain ⟨h1, h2⟩ := loop_reductionSheaf hA
  by_cases hξ : ξ 0 = q ^ 2
  · obtain ⟨e⟩ := h1 hξ
    obtain ⟨a, b, hab⟩ := loop_not_commute hℓ hℓ1 hq
    refine hab (e.injective ?_)
    rw [map_mul, map_mul]
    exact mul_comm (G := Γ(X, ⊤)) _ _
  · have : Nonempty (⊤ : X.Opens) := ⟨⟨h.some, trivial⟩⟩
    exact not_subsingleton Γ(X, ⊤) (h2 hξ)

variable (hℓ hℓ1 hq) in
/-- **`D_q` and not its opposite**: at `ξ = q²` there is a sheaf whose sections on `D(1)` are `D_q`
as an algebra over the functions, which act through quantum Frobenius.  As a ring this quantum torus
is isomorphic to its opposite, but not over its centre. -/
theorem loop_sections (hξ : ξ 0 = q ^ 2) (f : PowerSemiInvariants oneLoop (fun _ => 1) ℓ ξ 0 1)
    (hf : f.1 = 1) :
    ∃ (A : RingSheaf (PowerVariety oneLoop (fun _ => 1) ℓ ξ 0))
      (ι : (PowerVariety oneLoop (fun _ => 1) ℓ ξ 0).ringCatSheaf ⟶ A)
      (π : LoopAlgebra q ≃+* A.presheaf.obj (op (basicLocus f))),
      IsFrobeniusSheaf (Q := oneLoop) hℓ hℓ1 hq A ι ∧
        ∀ r : PowerSemiInvariants oneLoop (fun _ => 1) ℓ ξ 0 (1 * 0),
          π (Supplements.locusFrobenius oneLoop (fun _ => 1) hℓ hℓ1 hq r) =
            ι.hom.app (op (basicLocus f)) (fractionFunction f 0 r) := by
  obtain ⟨A, ι, hA, -⟩ :=
    reductionSheaf_exists_unique (Q := oneLoop) (d := fun _ => 1) ξ 0 hℓ hℓ1 hq
  obtain ⟨B, π, hB, hπ, hker, hfun⟩ := sections_one (Q := oneLoop) hA f hf
  obtain rfl : B = ⊤ := top_unique fun a _ => hB.ge (loop_invariant hℓ hℓ1 hq ξ a)
  have hb : ∀ b, π b = 0 → b = 0 := fun b hb => by
    have h0 : reductionIdeal (Q := oneLoop) (d := fun _ => 1) q ξ = ⊥ := by
      rw [show ξ = fun _ => q ^ 2 from
        funext fun v => (congrArg ξ (Subsingleton.elim v 0)).trans hξ]
      simpa [reductionIdeal] using MomentMapSanity.loop_ideal_bot (k := ℂ) q
    have h1 := (hker b).1 hb
    rw [h0, Submodule.mem_bot] at h1
    exact Subtype.ext h1
  exact ⟨A, ι, Subring.topEquiv.symm.trans (RingEquiv.ofBijective π
    ⟨(injective_iff_map_eq_zero π).2 hb, hπ⟩), hA, fun r => hfun r _ rfl⟩

end Loop

end QuantumGroup.SheafSanity

namespace Supplements.SheafSanity

open QuantumGroup SourceTargetQuiver ShortProofs ShortProofs.QuiverReductionTests

section Basic

variable {Q : SourceTargetQuiver.{0, 0}} {d : Q.I₀ → ℕ} {Z : Type} [CommRing Z] [Algebra ℂ Z]
  {σ : GlModuleAlgebra d Z} {I : Ideal Z} {θ : Q.I₀ → ℤ}

/-- `D(1)` is everything. -/
theorem basicLocus_one (e : σ.semiInvariants I θ 0) (he : e.1 = 1) : basicLocus e = ⊤ := by
  have h : σ.homogeneous I θ 0 e = 1 := Subtype.ext (by
    change Polynomial.monomial 0 (Ideal.Quotient.mk I e.1) = 1
    rw [he, map_one, Polynomial.monomial_zero_one])
  rw [basicLocus, h, Proj.basicOpen_one]

/-- `D(f g)` is the intersection of `D(f)` and `D(g)`. -/
theorem basicLocus_mul {m n : ℕ} (f : σ.semiInvariants I θ m) (g : σ.semiInvariants I θ n)
    (h : σ.semiInvariants I θ (m + n)) (hh : h.1 = f * g) :
    basicLocus h = basicLocus f ⊓ basicLocus g := by
  have e : σ.homogeneous I θ (m + n) h = σ.homogeneous I θ m f * σ.homogeneous I θ n g :=
    Subtype.ext (by
      change Polynomial.monomial (m + n) (Ideal.Quotient.mk I h.1) =
        Polynomial.monomial m (Ideal.Quotient.mk I f.1) *
          Polynomial.monomial n (Ideal.Quotient.mk I g.1)
      rw [hh, map_mul, Polynomial.monomial_mul_monomial])
  rw [basicLocus, e, Proj.basicOpen_mul]

/-- The sets `D(f)`, `f` of positive degree, form a basis. -/
theorem basicLocus_isBasis : TopologicalSpace.Opens.IsBasis
    {U | ∃ (m : ℕ) (f : σ.semiInvariants I θ m), 0 < m ∧ basicLocus f = U} := by
  refine TopologicalSpace.Opens.isBasis_iff_nbhd.2 fun {U x} hx => ?_
  obtain ⟨n, t, hn, ht, hxt, hU⟩ := QuiverSheaf.exists_basicOpen_le hx
  obtain ⟨f, rfl⟩ := QuiverReduction.exists_eq_homogeneous ht
  exact ⟨_, ⟨n, f, hn, rfl⟩, hxt, hU⟩

/-- **Elements of degree zero are no constants**: for a loop on a line the coordinate of the loop
vanishes at some points of the variety and not at others. -/
theorem basicLocus_loop (f : (FramedLocusRing.action oneLoop fun _ => 1).semiInvariants
      (FramedLocusRing.fibreIdeal ℂ oneLoop (fun _ => 1) 1) (0 : Fin 1 → ℤ) 0)
    (hf : f.1 = FramedLocusRing.gen ℂ oneLoop (fun _ => 1) (.inl 0) (0 : Fin 1) (0 : Fin 1)) :
    basicLocus f ≠ ⊥ ∧ basicLocus f ≠ ⊤ := by
  have hex : ∀ c : ℂ, ∃ P, P ∈ basicLocus f ↔ c ≠ 0 := fun c => by
    obtain ⟨x, h, -, hI⟩ := exists_representation (Q := oneLoop) (d := fun _ => 1) (B := ℂ)
      fun _ => Matrix.of fun _ _ => c
    have h' : x f = c := hf ▸ h (0 : Fin 1) (0 : Fin 1) (0 : Fin 1)
    exact ⟨_, (pointOf_mem_basicLocus_iff x hI one_pos
      ⟨1, QuiverReduction.one_semiInvariant_zero _ _ 1⟩ (by simp) f).trans (by rw [h'])⟩
  constructor <;> intro h
  · obtain ⟨P, hP⟩ := hex 1
    exact h.le (hP.2 one_ne_zero)
  · obtain ⟨P, hP⟩ := hex 0
    exact hP.1 (h ▸ trivial) rfl

end Basic

/-- **With pairs of invertible matrices at the loops** one gets the open part of the variety where
the determinants of the loops do not vanish, with the same stable points. -/
theorem stableLocus_invertibleLoops {Q : SourceTargetQuiver.{0, 0}} [DecidableEq Q.I₀]
    [Fintype Q.I₀] [Fintype Q.I₁] [LinearOrder Q.I₁] {d : Q.I₀ → ℕ} {g : Q.I₀ → ℂ} {θ : Q.I₀ → ℤ} :
    let σ := FramedCoordinateRing.action Q d
    let I := FramedCoordinateRing.fibreIdeal ℂ Q d g
    ∃ (j : Proj (σ.semiInvariantGrading I θ) ⟶ multiplicativeQuiverVariety Q d g θ)
      (_ : IsOpenImmersion j),
      (∀ x P, VarietySanity.IsPointOf P x → (P ∈ j.opensRange ↔ ∀ e (h : Q.s e = Q.t e),
        (Matrix.of fun i k => x (FramedLocusRing.gen ℂ Q d (.inl e) i
          (Fin.cast (congrArg d h) k))).det ≠ 0)) ∧
      j ⁻¹ᵁ stableLocus Q d g θ = ⨆ (m : ℕ) (f : σ.semiInvariants I θ m) (_ : 0 < m)
        (_ : ∀ x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ, (∀ z ∈ I, x z = 0) → x f ≠ 0 →
          FramedCoordinateRing.IsStablePoint θ x), basicLocus f := by
  intro σ I
  let h := QuiverReduction.isMomentChart_momentChart (Q := Q) (d := d)
  let c := h.isInvariantChart g θ
  have := c.isOpenImmersion_morphism
  refine ⟨c.morphism, this, fun x P hP => ?_, Supplements.preimage_stableLocus h g θ⟩
  have h1 : c.morphism.opensRange = basicLocus ⟨QuiverReduction.loopDeterminant Q d,
      QuiverReduction.loopDeterminant_mem (FramedLocusRing.fibreIdeal ℂ Q d g) θ⟩ :=
    TopologicalSpace.Opens.ext c.range_morphism
  refine (SetLike.ext_iff.1 h1 P).trans ((hP 0 _).trans ?_)
  change x (QuiverReduction.loopDeterminant Q d) ≠ 0 ↔ _
  rw [QuiverReduction.loopDeterminant, map_prod, Finset.prod_ne_zero_iff]
  refine ⟨fun H e he => ?_, fun H e _ => ?_⟩
  · have := H e (Finset.mem_univ e)
    rw [dif_pos he, AlgHom.map_det] at this
    exact this
  · split_ifs with he
    · rw [AlgHom.map_det]
      exact H e he
    · simp

end Supplements.SheafSanity

end
