# LeanNewtonDerivation

Can a freely released material probe acquire the acceleration predicted by
the clock signal of a weak source? This is the **GR-MOTION** project in
[C19Workspace](https://github.com/gpartin/C19Workspace). Free fall remains open.

## What Lean establishes

* [Phase](LeanNewtonDerivation/Phase.lean) reads the phase advance of the
  populated background directly from two adjacent native Ψ samples. At every
  exterior site its real part changes at first order by a positive constant
  times the relative clock deficit. Both readings belong to the same freely
  evolving point-source history.
* [Release](LeanNewtonDerivation/Release.lean) resolves two normalized samples
  into the two senses of local temporal rotation. A uniform reference phase
  produces an opposite component away from the source for sufficiently small
  nonzero strengths. Matching the local phase removes this component in the
  two-sample test. This does not select an eigenmode of a coupled moving packet.
* [Gradient](LeanNewtonDerivation/Gradient.lean) derives the outward slope
  of the weak clock deficit. For fixed physical radii r and r+b, the continuum
  slope is −ΓM/[r(r+b)]. As b decreases to zero it approaches **−ΓM/r²**.
  M is the first variation of source energy at the origin and Γ is the
  coefficient of the existing clock response in lattice normalization.
  The distance hypotheses are geometric. An inhabitant's material ruler
  and trajectory are still needed to interpret this as acceleration.

The next proof must connect a localized disturbance to coupled Ψ and χ
evolution and bound the effect of release phase on its measured motion.
See [stages and assumptions](STAGES.md) and the [unchanged v40.5 action](FRAMEWORK.md).

## Reproduce

Use Lean 4.36.0 with the committed Lake manifest and Python 3.

```sh
lake exe cache get
python -B verify.py
```

From a pinned C19Workspace checkout with its shared packages configured, run
`python -X utf8 c19.py verify LeanNewtonDerivation` instead. Verification builds
every project module and audits all local declarations for dependencies outside
the standard Lean foundations. The discovery workflow indexes published proofs.
The Lean verification command runs separately.

The [gravity proof](https://github.com/gpartin/LeanGravityDerivation/tree/dc0c63d353f2d241147eff7d3fd59e23cf5a8c4d)
provides the source and clock limit. [C19Core](https://github.com/gpartin/C19Core/tree/256162ba4119650411258c4776638458ad21a481)
provides the native variational dynamics and centered recurrence. The audit
and verification scripts adapt the MIT-licensed gravity project tooling.
