(set-logic QF_UFBV)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun code () (_ BitVec 32))
(assert
 (let ((?x129 (ite (and (bvsge code (_ bv4294966897 32)) (bvsle code (_ bv4294966996 32))) (_ bv1 64) (_ bv0 64))))
(let (($x4267 (and (= ((_ extract 31 7) (bvadd (_ bv399 32) code)) (_ bv0 25)) (= ((_ extract 31 31) (bvadd (_ bv399 32) code)) (_ bv0 1)))))
(let (($x6004 (or (not $x4267) (and (bvule ((_ extract 6 0) code) (_ bv112 7)) (bvule (_ bv85 7) ((_ extract 6 0) code))))))
(let ((?x387 (ite $x6004 (_ bv0 64) (_ bv1 64))))
(let (($x3966 (or (and true (and (distinct ?x387 ?x129) true)))))
(let (($x160 (not (or true))))
(or $x160 $x3966))))))))
(check-sat)
