#include <xrpl/basics/MathUtilities.h>
#include <xrpl/basics/chrono.h>
#include <xrpl/ledger/LedgerTiming.h>
#include <xrpl/protocol/SeqProxy.h>
#include <xrpl/protocol/TER.h>

using U = std::uint32_t;
using I = std::int64_t;
using D = xrpl::NetClock::duration;
using T = xrpl::NetClock::time_point;
static_assert(std::is_same_v<xrpl::NetClock::rep, U>);

extern "C" {
bool valid(I s) { return xrpl::isValidTimeResolution(std::chrono::seconds{s}); }
U next_res(U r, bool agreed, U seq) { return xrpl::getNextLedgerTimeResolution(D{r}, agreed, seq).count(); }
U rounded(U t, U r) { return xrpl::roundCloseTime(T{D{t}},D{r}).time_since_epoch().count(); }
U effective(U t, U r, U prior) {
    return xrpl::effCloseTime(T{D{t}},D{r},T{D{prior}}).time_since_epoch().count();
}

#define CHECK_OP(name, fun) \
bool name##_fits(I x,I y) { return xrpl::fun(x,y).has_value(); } \
I name##_value(I x,I y) { return xrpl::fun(x,y).value_or(0); }
CHECK_OP(add, checkedAdd)
CHECK_OP(sub, checkedSub)

#define PROXY(name, op) \
bool name(bool at,U av,bool bt,U bv) { \
    using P=xrpl::SeqProxy; \
    return (at ? P::rawTicket(av) : P::rawSequence(av)) op (bt ? P::rawTicket(bv) : P::rawSequence(bv)); \
}
PROXY(proxy_lt,<)
PROXY(proxy_eq,==)
PROXY(proxy_le,<=)
PROXY(proxy_gt,>)
PROXY(proxy_ge,>=)

#define CLASSIFY(name, fun) bool name(int code) { return xrpl::fun(xrpl::TER::fromInt(code)); }
CLASSIFY(local_error, isTelLocal)
CLASSIFY(malformed, isTemMalformed)
CLASSIFY(failure, isTefFailure)
CLASSIFY(retry, isTerRetry)
CLASSIFY(success, isTesSuccess)
CLASSIFY(claim, isTecClaim)
}
