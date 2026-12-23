/-
Blobs in compact piecewise-linear manifolds, their configurations and labels.
-/
import Canon.StatementNotions.PLLocalRelations

/-!
# Blobs

A blob in a manifold `X` is a ball `D` with a map `D → X` that occurs in a gluing decomposition of
`X`: the ball is a component of one of the stages.  Parts of the boundary of `D` may be glued to
each other in `X`, so that the image need not be a ball.

A finite set of blobs is a configuration along which a field on `X` splits, if one gluing
decomposition of `X` contains all of them and the field is obtained by gluing along it.

## Main definitions

* `PLBlob.Blob X`: the blobs in `X`.
* `PLBlob.SystemOfFields.IsCut Q x`: the field `x` splits along the configuration `Q`.
* `PLBlob.SystemOfFields.replace b e x`: the field `x` with its restriction to `b` replaced by `e`.
* `PLBlob.LocalRelations.relOn b x`: the local relations on `b` with the boundary value of `x`.
-/

open Set Function

noncomputable section

namespace PLBlob

namespace GluingSequence

/-- The map `p : D → W` is the inclusion of a **summand** `D` of `M`, followed by the gluings. -/
def HasSummand {k : ℕ} {D M W : Manifold k} (h : GluingSequence M W) (p : D → W) : Prop :=
  ∃ (R : Manifold k) (i : D → M) (j : R → M), Manifold.IsSum i j ∧ h.proj ∘ i = p

/-- The map `p : D → W` is the inclusion of a summand `D` of a **stage** of the gluing
decomposition, followed by the remaining gluings. -/
def HasPart : ∀ {k : ℕ} {D M W : Manifold k}, GluingSequence M W → (D → W) → Prop
  | _, _, _, _, .homeo e, p => (homeo e).HasSummand p
  | _, _, _, _, .glue g h, p => (glue g h).HasSummand p ∨ h.HasPart p

end GluingSequence

/-- The field `w` on `W` **splits** along the gluing decomposition `h`: it is obtained from the
field `m` on the first stage by gluing step by step. -/
def SystemOfFields.Splits {n : ℕ} (S : SystemOfFields n) : ∀ {k : ℕ} {M W : Manifold k},
    GluingSequence M W → S.Field W → S.Field M → Prop
  | _, _, _, .homeo e, w, m => S.Restricts e w m
  | _, _, _, .glue g h, w, m => ∃ z, S.Splits h w z ∧ S.Restricts g.proj z m

/-- The map `p : D → X` is the inclusion of a **part** of `X`: it occurs in a gluing decomposition
of `X`. -/
def IsPart {k : ℕ} {D X : Manifold k} (p : D → X) : Prop :=
  ∃ (M : Manifold k) (h : GluingSequence M X), h.HasPart p

variable {k : ℕ}

/-- The parametrised blobs in `X`: the balls with a map to `X` that occurs in a gluing decomposition
of `X`. -/
abbrev BallIn (X : Manifold (k + 1)) : Type :=
  {b : Σ D : Manifold (k + 1), D → X // b.1.IsBall ∧ IsPart b.2}

/-- Two parametrised blobs are equivalent if they differ by a homeomorphism of the balls. -/
instance BallIn.setoid (X : Manifold (k + 1)) : Setoid (BallIn X) where
  r b b' := ∃ e : b.1.1.Homeo b'.1.1, b'.1.2 ∘ e = b.1.2
  iseqv :=
    { refl b := ⟨.refl _, rfl⟩
      symm := fun {b b'} ⟨e, he⟩ => ⟨e.symm, funext fun x => by simp [← he]⟩
      trans := fun {b b' b''} ⟨e, he⟩ ⟨e', he'⟩ =>
        ⟨e.trans e', funext fun x => by simp [← he, ← he']⟩ }

/-- A **blob** in `X`: a ball with a map to `X` that is a component of a stage of a gluing
decomposition of `X`, up to reparametrisation of the ball.

See more: morrison-walker-blob-complex p.23
Convention: a blob is the ball with its map to `X`, not only the image of that map, because fields are restricted to the ball. -/
def Blob (X : Manifold (k + 1)) : Type := Quotient (BallIn.setoid X)

namespace Blob

variable {X : Manifold (k + 1)}

/-- The ball of a blob. -/
def ball (b : Blob X) : Manifold (k + 1) := (Quotient.out b).1.1

/-- The map from the ball of a blob. -/
def map (b : Blob X) : b.ball → X := (Quotient.out b).1.2

theorem isBall_ball (b : Blob X) : b.ball.IsBall := (Quotient.out b).2.1

theorem isPart_map (b : Blob X) : IsPart b.map := (Quotient.out b).2.2

/-- The blob `b` **lies inside** `b'` if it is a blob of the ball of `b'`. -/
instance : LE (Blob X) := ⟨fun b b' => ∃ t : b.ball → b'.ball, IsPart t ∧ b'.map ∘ t = b.map⟩

end Blob

namespace SystemOfFields

variable {n : ℕ} (S : SystemOfFields n) {X : Manifold (k + 1)}

/-- The finite set `Q` of blobs in `X` is a **configuration** and the field `x` on `X` **splits**
along it: all blobs are components of stages of one gluing decomposition of `X`, and the field is
obtained by gluing along it.

See more: morrison-walker-blob-complex p.23 -/
def IsCut (Q : Finset (Blob X)) (x : S.Field X) : Prop :=
  ∃ (M : Manifold (k + 1)) (h : GluingSequence M X) (m : S.Field M),
    S.Splits h x m ∧ ∀ b ∈ Q, h.HasPart b.map

theorem nonempty_field_source {M W : Manifold k} (h : GluingSequence M W) (w : S.Field W) :
    Nonempty (S.Field M) := by
  induction h with
  | homeo e => exact ⟨S.map e.symm w⟩
  | glue g h ih =>
    obtain ⟨z⟩ := ih w
    obtain ⟨_, x, -⟩ := S.exists_splitting_near g z 1 one_pos
    exact ⟨x⟩

/-- If `X` has a field, then every part of `X` has one. -/
theorem nonempty_field_of_isPart {D X : Manifold k} {p : D → X} (hp : IsPart p) (x : S.Field X) :
    Nonempty (S.Field D) := by
  have key : ∀ {k : ℕ} {D M W : Manifold k} {h : GluingSequence M W} {p : D → W},
      h.HasSummand p → S.Field W → Nonempty (S.Field D) := fun {_ _ _ _ h _} ⟨_, _, _, hij, _⟩ w =>
    let ⟨m⟩ := S.nonempty_field_source h w
    (S.exists_restricts_summand hij m).nonempty
  obtain ⟨M, h, hp⟩ := hp
  induction h with
  | homeo e => exact key hp x
  | glue g h ih => exact hp.elim (key · x) (ih x)

/-- The **restriction** of a field to a blob; an arbitrary field if the field does not split along
the blob. -/
def restrict (b : Blob X) (x : S.Field X) : S.Field b.ball :=
  @Classical.epsilon _ (S.nonempty_field_of_isPart b.isPart_map x) (S.Restricts b.map x)

/-- The fields `x` and `x'` on `X` **agree outside** the part `D` of `X`: they are glued from fields
on `D` and another manifold that have the same boundary values and agree on the latter. -/
def SameOutside {D : Manifold (k + 1)} (p : D → X) (x x' : S.Field X) : Prop :=
  ∃ (R M : Manifold (k + 1)) (i : D → M) (j : R → M) (h : GluingSequence M X) (m m' : S.Field M),
    Manifold.IsSum i j ∧ h.proj ∘ i = p ∧ S.Splits h x m ∧ S.Splits h x' m' ∧ S.bd m = S.bd m' ∧
      ∃ r, S.Restricts j m r ∧ S.Restricts j m' r

open Classical in
/-- The field `x` with its restriction to the blob `b` **replaced** by `e`; the field `x` itself if
that is not possible, because the boundary values differ. -/
def replace (b : Blob X) (e : S.Field b.ball) (x : S.Field X) : S.Field X :=
  if h : ∃ x', S.SameOutside b.map x x' ∧ S.Restricts b.map x' e then h.choose else x

end SystemOfFields

/-- The **local relations on the blob** `b` with the boundary value of the field `x`. -/
def LocalRelations.relOn {n : ℕ} {S : SystemOfFields (n + 1)} {K : Type*} [CommRing K]
    (U : LocalRelations S K) {X : Manifold (n + 1)} (b : Blob X) (x : S.Field X) :
    Submodule K (S.Field b.ball →₀ K) :=
  U.rel b.ball b.isBall_ball (S.bd (S.restrict b x))

end PLBlob

end
