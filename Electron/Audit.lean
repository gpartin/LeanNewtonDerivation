import Electron.Boundary
import Electron.Far
import Electron.Spectrum
import Electron.Extract
import Electron.Comparison
import Electron.Duration
import Electron.PairDirection
import Electron.WeakThreshold
open Lean Meta Elab Command

private meta def allowedFoundationAxiom (name : Name) : Bool :=
  name == ``propext || name == ``Classical.choice || name == ``Quot.sound

run_cmd do
  let expected : List String := ["Electron.Rest", "Electron.Boundary", "Electron.Response",
    "Electron.Far", "Electron.Spectrum",
    "Electron.Fourier", "Electron.Modes", "Electron.Evolution", "Electron.Launch", "Electron.Tail", "Electron.Control",
     "Electron.Balance", "Electron.Impulse", "Electron.Recoil", "Electron.Skew", "Electron.Center",
    "Electron.Interference", "Electron.Radial", "Electron.HalfTurn", "Electron.Fold", "Electron.Seven", "Electron.Epoch", "Electron.PhasePair", "Electron.Extract", "Electron.Comparison",
    "Electron.Budget", "Electron.Parts", "Electron.LimitBound", "Electron.Duration", "Electron.FocusRows", "Electron.PhaseCost", "Electron.PairDirection", "Electron.WeakThreshold"]
  let env ← getEnv
  for m in expected do
    unless env.header.moduleNames.any (fun n => n.toString == m) do
      throwError "missing module {m}"
  for h : moduleIdx in *...env.header.moduleNames.size do
    let moduleName := env.header.moduleNames[moduleIdx]
    if expected.contains moduleName.toString then
      logInfo m!"NewtonElectron_AUDITED_MODULE {moduleName}"
      let moduleData := env.header.moduleData[moduleIdx]!
      for h : declarationIdx in *...moduleData.constNames.size do
        let name := moduleData.constNames[declarationIdx]
        let some _info := env.find? name |
          throwError "production declaration missing from environment: {name}"
        let axioms ← Lean.collectAxioms name
        if axioms.contains name then
          throwError "custom axiom declaration in production module: {name}"
        if axioms.contains ``sorryAx then
          throwError "production declaration contains sorry: {name}"
        for axiomName in axioms do
          unless allowedFoundationAxiom axiomName do
            throwError
              "production declaration {name} depends on nonstandard axiom: {axiomName}"
  logInfo "NewtonElectron_ENVIRONMENT_AUDIT_PASS"

#print axioms LeanNewton.Electron.restCharge
#print axioms LeanNewton.Electron.rootLaw
#print axioms LeanNewton.Electron.release
#print axioms LeanNewton.Electron.populatedMismatch
#print axioms LeanNewton.Electron.releaseComponents
#print axioms LeanNewton.Electron.modal
#print axioms LeanNewton.Electron.centeredMode
#print axioms LeanNewton.Electron.restOnly
#print axioms LeanNewton.Electron.pointMismatch
#print axioms LeanNewton.Electron.inverseSquare
#print axioms LeanNewton.Electron.fixedVersusTuned
#print axioms LeanNewton.Electron.inward
#print axioms LeanNewton.Electron.edgeLaw
#print axioms LeanNewton.Electron.spill

#print axioms LeanNewton.Electron.Wave.point
#print axioms LeanNewton.Electron.Wave.band
#print axioms LeanNewton.Electron.Wave.focus
#print axioms LeanNewton.Electron.Wave.priorPositive
#print axioms LeanNewton.Electron.Wave.centeredPacket
#print axioms LeanNewton.Electron.Wave.released
#print axioms LeanNewton.Electron.Wave.totalPos
#print axioms LeanNewton.Electron.Wave.startsAtRest
#print axioms LeanNewton.Electron.Wave.realTail
#print axioms LeanNewton.Electron.Wave.tailFlow
#print axioms LeanNewton.Electron.Wave.noDrift
#print axioms LeanNewton.Electron.Wave.conserved
#print axioms LeanNewton.Electron.Wave.firstFull
#print axioms LeanNewton.Electron.Wave.fullCharge
#print axioms LeanNewton.Electron.Wave.matched
#print axioms LeanNewton.Electron.Wave.departure
#print axioms LeanNewton.Electron.Wave.mixed
#print axioms LeanNewton.Electron.Wave.skewLaw
#print axioms LeanNewton.Electron.Wave.outwardSignal
#print axioms LeanNewton.Electron.Wave.sourceStill
#print axioms LeanNewton.Electron.Wave.early
#print axioms LeanNewton.Electron.Wave.liveAcceleration
#print axioms LeanNewton.Electron.Wave.centerAcceleration_ne_zero
#print axioms LeanNewton.Electron.Wave.centerAcceleration_pos
#print axioms LeanNewton.Electron.Wave.centerAcceleration_neg
#print axioms LeanNewton.Electron.Wave.centerAcceleration_continuous
#print axioms LeanNewton.Electron.Wave.positive_background_stable
#print axioms LeanNewton.Electron.Wave.negative_background_stable
#print axioms LeanNewton.Electron.Wave.zero_background_centerAcceleration
#print axioms LeanNewton.Electron.Wave.wholeAcceleration
#print axioms LeanNewton.Electron.Wave.splitFlow
#print axioms LeanNewton.Electron.Wave.reduceFull
#print axioms LeanNewton.Electron.Wave.radialLaw
#print axioms LeanNewton.Electron.Wave.inward_iff
#print axioms LeanNewton.Electron.Wave.noChange
#print axioms LeanNewton.Electron.Wave.halfTrial
#print axioms LeanNewton.Electron.Wave.unchangedCenter
#print axioms LeanNewton.Electron.Wave.foldLinks
#print axioms LeanNewton.Electron.Wave.sevenDirections
#print axioms LeanNewton.Electron.Wave.signTest
#print axioms LeanNewton.Electron.Wave.telescope
#print axioms LeanNewton.Electron.Wave.accumulated
#print axioms LeanNewton.Electron.Wave.meanSign
#print axioms LeanNewton.Electron.Wave.returnTest
#print axioms LeanNewton.Electron.Wave.resolveFlow
#print axioms LeanNewton.Electron.Wave.centerLinkLaw
#print axioms LeanNewton.Electron.Wave.firstGravity
#print axioms LeanNewton.Electron.Wave.firstThreshold
#print axioms LeanNewton.Electron.Wave.ratioLaw
#print axioms LeanNewton.Electron.Wave.comparison
#print axioms LeanNewton.Electron.Wave.nativeFlowBound
#print axioms LeanNewton.Electron.Wave.projectedWeights
#print axioms LeanNewton.Electron.Wave.summationByParts
#print axioms LeanNewton.Electron.Wave.momentBound
#print axioms LeanNewton.Electron.Wave.finiteBudget
#print axioms LeanNewton.Electron.Wave.cost
#print axioms LeanNewton.Electron.Wave.sublinearZero
#print axioms LeanNewton.Electron.Wave.boundedZero
#print axioms LeanNewton.Electron.Wave.noFixedInverseSquare
#print axioms LeanNewton.Electron.Wave.sustainedAcceleration_requires_unboundedArea
#print axioms LeanNewton.Electron.Wave.focusRows
#print axioms LeanNewton.Electron.Wave.phaseLaw
#print axioms LeanNewton.Electron.Wave.strictLag
#print axioms LeanNewton.Electron.Wave.transferLimit
#print axioms LeanNewton.Electron.Wave.pairOutward
#print axioms LeanNewton.Electron.Wave.signedInverseSquare
